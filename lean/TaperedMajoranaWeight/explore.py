"""Exact small frames for the Phase A gate. Run with --max-n 7 --witnesses.

Qubit 0 is the leftmost letter. A residual weight just omits the pinned
coordinates. A single Majorana changes parity sector.
"""

from __future__ import annotations

import argparse
from collections import deque
from functools import cache, reduce
from itertools import combinations, product
from operator import or_, xor

import z3


def total(rows: list[str], skip: int = 0) -> int:
    return sum(letter != "I" for row in rows for letter in row[skip:])


def check_frame(rows: list[str], n: int, blocks: tuple[int, ...] = ()) -> None:
    """Check witnesses directly from letters, independently of the construction."""
    assert len(rows) == 2 * n
    assert all(len(row) == n and set(row) <= set("IXYZ") for row in rows)
    for a, b in combinations(rows, 2):
        assert sum(x != y and "I" not in (x, y) for x, y in zip(a, b)) % 2 == 1
    if blocks:
        assert sum(blocks) == n
    start = 0
    for pin, size in enumerate(blocks):
        group = rows[start : start + 2 * size]
        for q in range(n):
            code = reduce(xor, ("IXZY".index(row[q]) for row in group))
            assert code == (2 if pin == q else 0)
        start += 2 * size


def forest(roots: list[str], fresh_qubits: range) -> list[str]:
    """Full ternary trees, one new qubit per breadth-first leaf expansion."""
    leaves = deque(roots)
    for q in fresh_qubits:
        leaf = leaves.popleft()
        assert leaf[q] == "I"
        leaves.extend(leaf[:q] + axis + leaf[q + 1 :] for axis in "XYZ")
    return list(leaves)


def free_frame(n: int) -> list[str]:
    return forest(["I" * n], range(n))[:-1]  # omit a deepest leaf


def parity_frame(n: int) -> list[str]:
    return forest([axis + "I" * (n - 1) for axis in "XY"], range(1, n))


def spin_frame(up: int, down: int) -> list[str]:
    # A Z on the other pivot of each row of the smaller block implements
    # cross-spin anticommutation. Its even multiplicity preserves both parities.
    prefix_up = ["XZ", "YZ"] if up <= down else ["XI", "YI"]
    prefix_down = ["IX", "IY"] if up <= down else ["ZX", "ZY"]
    tail = "I" * (up + down - 2)
    return forest([p + tail for p in prefix_up], range(2, up + 1)) + forest(
        [p + tail for p in prefix_down], range(up + 1, up + down)
    )


@cache
def certify_lengths(count: int, qubits: int, capacity: int, attained: int) -> None:
    """Exclude every cheaper histogram, a relaxation of the full Pauli search.

    A word of weight j agrees with 3**(qubits-j) product-axis choices.
    An anticommuting class has disjoint choices. After stripping pinned
    coordinates each spin block is the union of two such classes (own X/Y).
    Histograms remove all row permutations and all local axis labels.
    """
    solver = z3.SolverFor("QF_LIA")
    counts = z3.IntVector("multiplicity", qubits + 1)
    solver.add(*(c >= 0 for c in counts), z3.Sum(counts) == count)
    settings = z3.Sum([3 ** (qubits - j) * c for j, c in enumerate(counts)])
    solver.add(settings <= capacity * 3**qubits)
    solver.add(z3.Sum([j * c for j, c in enumerate(counts)]) < attained)
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError(f"no lower certificate for {(count, qubits, capacity, attained)}: {result}")


def forest_cost(n: int) -> int:
    """Residual cost for two roots and n-1 internal vertices."""
    h, power = 0, 1
    while 3 * power <= n:
        h, power = h + 1, 3 * power
    return 2 * n * h + 3 * (n - power)


def spin_profiles(size: int):
    """One representative per within-spin row permutation and own X/Y swap."""
    m = 2 * size
    for tagged in range(0, m + 1, 2):  # even Z count on the other pivot
        flag = (1 << tagged) - 1
        for y_tag in range(tagged + 1):
            for y_bare in range(m - tagged + 1):
                if (y_tag + y_bare) % 2 != 1:
                    continue
                if (y_tag, y_bare) > (tagged - y_tag, m - tagged - y_bare):
                    continue
                own_y = ((1 << y_tag) - 1) | (((1 << y_bare) - 1) << tagged)
                yield own_y, flag


def dot(a: int, b: int) -> int:
    return (a & b).bit_count() % 2


def cheap_planes(space: list[int], limit: int, after: tuple[int, int, int]):
    """One ordered representative (cost, x, z) per nondegenerate binary plane."""
    short = [v for v in space if v.bit_count() <= limit]
    for x, z in combinations(short, 2):
        if z >= (x ^ z) or not dot(x, z):
            continue
        plane = ((x | z).bit_count(), x, z)
        if plane[0] <= limit and plane > after:
            yield plane


def complete(space: list[int], left: int, budget: int, after=(0, 0, 0)):
    """Find orthogonal spectator planes within the budget, or exhaust them."""
    if left == 0:
        return [] if budget >= 0 else None
    # Each row in the union needs a letter. Even x,z with odd intersection
    # require at least three rows per spectator plane.
    if budget < max(left * max(3, after[0]), reduce(or_, space, 0).bit_count()):
        return None
    for plane in cheap_planes(space, budget // left, after):
        weight, x, z = plane
        rest = [v for v in space if not dot(v, x) and not dot(v, z)]
        solution = complete(rest, left - 1, budget - weight, plane)
        if solution is not None:
            return [(x, z), *solution]
    return None


def exact_spin_pre(up: int, down: int, witness: list[str], residual_min: int) -> list[str]:
    """Enumerate every competing pivot profile and orthogonal completion.

    The row Gram G = I + 11^T is its own inverse in even dimension. Thus
    V J V^T = G iff V^T G V = J for the square frame matrix V. Pairing
    columns uses dot(a,b) XOR (parity(a) AND parity(b)). The two x columns
    are the block indicators. Spectator columns are even on each block,
    so every pairing involving a spectator reduces to the ordinary dot.
    """
    n = up + down
    x_up = (1 << (2 * up)) - 1
    x_down = ((1 << (2 * down)) - 1) << (2 * up)
    even = [v for v in range(1, 1 << (2 * n)) if not dot(v, x_up) and not dot(v, x_down)]
    for (y_up, flag_up), (y_down, flag_down) in product(spin_profiles(up), spin_profiles(down)):
        z_up = y_up | (flag_down << (2 * up))
        z_down = flag_up | (y_down << (2 * up))
        if not dot(z_up, z_down):  # both have odd parity; their Gram pairing must vanish
            continue
        pin_cost = 2 * n + flag_up.bit_count() + flag_down.bit_count()
        if pin_cost + residual_min >= total(witness):
            continue
        space = [v for v in even if not dot(v, z_up) and not dot(v, z_down)]
        while pin_cost + residual_min < total(witness):
            tail = complete(space, n - 2, total(witness) - 1 - pin_cost)
            if tail is None:
                break
            columns = [(x_up, z_up), (x_down, z_down), *tail]
            rows = [
                "".join("IXZY"[((x >> j) & 1) + 2 * ((z >> j) & 1)] for x, z in columns)
                for j in range(2 * n)
            ]
            check_frame(rows, n, (up, down))
            assert total(rows) < total(witness)
            witness = rows
    return witness


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=5)
    parser.add_argument("--witnesses", action="store_true")
    args = parser.parse_args()
    if args.max_n < 1:
        parser.error("--max-n must be positive")
    for n in range(1, args.max_n + 1):
        free, one = free_frame(n), parity_frame(n)
        check_frame(free, n)
        check_frame(one, n, (n,))
        certify_lengths(2 * n, n, 1, total(free))
        certify_lengths(2 * n, n - 1, 2, total(one, 1))
        assert total(one, 1) == forest_cost(n) and total(one) == 2 * n + forest_cost(n)
        print(f"n={n}  free={total(free)}  one_pre={total(one)}  one_rest={total(one, 1)}", flush=True)
        if args.witnesses:
            print("  free", *free)
            print("  one ", *one)
        for up in range(1, n // 2 + 1):
            down = n - up
            spin = spin_frame(up, down)
            check_frame(spin, n, (up, down))
            for group in (spin[:2 * up], spin[2 * up:]):
                certify_lengths(len(group), n - 2, 2, total(group, 2))
            residual = total(spin, 2)
            assert residual == forest_cost(up) + forest_cost(down)
            best = exact_spin_pre(up, down, spin, residual)
            print(f"  split={up}+{down}  two_pre={total(best)}  two_rest={residual}", flush=True)
            if args.witnesses:
                print("    pre ", *best)
                print("    rest", *spin)


if __name__ == "__main__":
    main()
