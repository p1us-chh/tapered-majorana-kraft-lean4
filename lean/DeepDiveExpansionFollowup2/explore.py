"""Exact checks of labelled residual Pauli-weight budgets with pinned block parities."""

from collections import Counter
from functools import reduce
from heapq import heapify, heappop, heappush
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from operator import xor
from random import Random

import z3


type Tree = int | tuple[Tree, Tree, Tree]
LETTERS = "IXZY"  # x bit first, z bit second


def scaled_mass(caps):
    height = max(caps)
    return sum(3 ** (height - c) for c in caps), 2 * 3**height


def fits(caps):
    used, available = scaled_mass(caps)
    return used <= available


def two_roots(labels, caps) -> list[Tree] | None:
    """Coalesce the three largest budgets, reserving one level for their parent."""
    queue = [(-caps[i], i, i) for i in labels]
    heapify(queue)
    serial = len(caps)
    while len(queue) > 2:
        a, b, c = (heappop(queue) for _ in range(3))
        parent_cap = -c[0] - 1
        if parent_cap < 0:
            return None
        heappush(queue, (-parent_cap, serial, (a[2], b[2], c[2])))
        serial += 1
    return [entry[2] for entry in queue]


def realize(blocks, pins, caps):
    """Build on exactly n qubits, using the specified row labels and pivot sites."""
    assert len(caps) % 2 == 0 and all(c >= 0 for c in caps)
    n = len(caps) // 2
    assert sorted(i for block in blocks for i in block) == list(range(2 * n))
    assert all(block and len(block) % 2 == 0 for block in blocks)
    assert len(set(pins)) == len(pins) == len(blocks) and all(0 <= q < n for q in pins)
    fresh = iter(q for q in range(n) if q not in pins)
    words = [""] * (2 * n)

    def fill(tree, word):
        if isinstance(tree, int):
            words[tree] = "".join(word)
            return
        q = next(fresh)
        for child, axis in zip(tree, "XYZ", strict=True):
            fill(child, word[:q] + [axis] + word[q + 1:])

    for b, block in enumerate(blocks):
        roots = two_roots(block, caps)
        if roots is None:
            return None
        word = ["I"] * n
        for q in pins[:b]:
            word[q] = "Z"
        for tree, axis in zip(roots, "XY", strict=True):
            word[pins[b]] = axis
            fill(tree, word)
    assert next(fresh, None) is None
    return words


def audit(words, blocks, pins, caps):
    """Check the actual Pauli letters and return the two witness properties."""
    n = len(caps) // 2
    assert len(words) == 2 * n and all(len(w) == n and set(w) <= set(LETTERS) for w in words)
    spectators = set(range(n)).difference(pins)
    supports = [{q for q in spectators if w[q] != "I"} for w in words]
    assert all(len(s) <= c for s, c in zip(supports, caps, strict=True))
    conflicts = [sum(a != b and "I" not in (a, b) for a, b in zip(u, v))
                 for u, v in combinations(words, 2)]
    assert all(count % 2 == 1 for count in conflicts)
    for block, pin in zip(blocks, pins, strict=True):
        for q in range(n):
            value = reduce(xor, (LETTERS.index(words[i][q]) for i in block))
            assert value == (2 if pin == q else 0)
    active = [set().union(*(supports[i] for i in block)) for block in blocks]
    return all(a.isdisjoint(b) for a, b in combinations(active, 2)), all(c == 1 for c in conflicts)


def advance(profiles):
    """Enumerate all sorted leaf-depth profiles by splitting a single leaf."""
    return {tuple(sorted(p[:i] + p[i + 1:] + (d + 1,) * 3))
            for p in profiles for i, d in enumerate(p) if i == 0 or p[i - 1] != d}


def forest_checks():
    profiles = {(0, 0)}
    sorted_counts, labelled_counts = [], []
    checked = 0
    for n in range(1, 13):
        sorted_counts.append(len(profiles))
        labelled_counts.append(sum(factorial(2 * n) // prod(factorial(t) for t in Counter(p).values())
                                   for p in profiles))
        if n <= 7:
            for caps in combinations_with_replacement(range(n), 2 * n):
                mass, capacity = scaled_mass(caps)
                dominated = any(all(x <= y for x, y in zip(p, caps)) for p in profiles)
                assert (caps in profiles) == (mass == capacity)
                assert dominated == (mass <= capacity)
                assert (two_roots(range(2 * n), caps) is not None) == dominated
                checked += 1
        if n < 12:
            profiles = advance(profiles)
    print(f"Compared {checked} sorted budgets through seven modes against all forest profiles.")
    print("Sorted frontier counts:", sorted_counts)
    print("Labelled frontier counts:", labelled_counts[:7])


def raw_solver(blocks, pins):
    """Unrestricted binary symplectic frames: no tree, conflict-count or disjointness constraints."""
    n = sum(map(len, blocks)) // 2
    xs = [z3.BitVec(f"x{i}", n) for i in range(2 * n)]
    zs = [z3.BitVec(f"z{i}", n) for i in range(2 * n)]
    solver = z3.Solver()
    for i, j in combinations(range(2 * n), 2):
        anti = (xs[i] & zs[j]) ^ (zs[i] & xs[j])
        odd = reduce(z3.Xor, (z3.Extract(q, q, anti) == 1 for q in range(n)), z3.BoolVal(False))
        solver.add(odd)
    for block, pin in zip(blocks, pins, strict=True):
        solver.add(reduce(xor, (xs[i] for i in block)) == 0)
        solver.add(reduce(xor, (zs[i] for i in block)) == 1 << pin)
    remaining = [q for q in range(n) if q not in pins]
    weights = [z3.Sum([z3.If(z3.Extract(q, q, x | z) == 1, 1, 0) for q in remaining])
               if remaining else z3.IntVal(0) for x, z in zip(xs, zs)]

    def solve(caps):
        result = solver.check(*(w <= c for w, c in zip(weights, caps, strict=True)))
        if result == z3.unsat:
            return None
        assert result == z3.sat, solver.reason_unknown()
        m = solver.model()
        words = []
        for x, z in zip(xs, zs):
            a, b = m.eval(x).as_long(), m.eval(z).as_long()
            words.append("".join(LETTERS[((a >> q) & 1) + 2 * ((b >> q) & 1)] for q in range(n)))
        return words

    return solve


def small_pauli_checks():
    sat = unsat = 0
    # Every split through three modes up to block ordering, plus two four-mode splits.
    for sizes in [(1,), (2,), (1, 1), (3,), (1, 2), (1, 1, 1), (2, 2), (1, 1, 2)]:
        n = sum(sizes)
        blocks = [list(range(2 * sum(sizes[:b]), 2 * sum(sizes[:b + 1]))) for b in range(len(sizes))]
        pins = list(range(n - 1, n - len(blocks) - 1, -1))
        solve = raw_solver(blocks, pins)
        depth = n - len(blocks)
        options = [combinations_with_replacement(range(depth + 1), len(block)) for block in blocks]
        for parts in product(*options):
            caps = sum(parts, ())
            expected = all(fits(part) for part in parts)
            model = solve(caps)
            assert (model is not None) == expected, (sizes, parts)
            witness = realize(blocks, pins, caps)
            assert (witness is not None) == expected
            if model is None:
                unsat += 1
            else:
                sat += 1
                audit(model, blocks, pins, caps)
                assert audit(witness, blocks, pins, caps) == (True, True)
    print(f"Raw Pauli Z3 checks: {sat} feasible, {unsat} infeasible budget multisets by block.")


def mixed_blocks():
    assert realize([], [], []) == []
    rng = Random(832)
    for sizes in [(1, 2, 3), (2, 3, 4, 5), (1, 1, 2, 4, 8)]:
        n = sum(sizes)
        for trial in range(40):
            labels = list(range(2 * n))
            rng.shuffle(labels)
            blocks, caps = [], [0] * (2 * n)
            for size in sizes:
                block, labels = labels[:2 * size], labels[2 * size:]
                depths = [0, 0]
                for _ in range(size - 1):
                    child = depths.pop(rng.randrange(len(depths))) + 1
                    depths.extend([child] * 3)
                rng.shuffle(depths)
                for i, d in zip(block, depths):
                    caps[i] = d if trial % 2 == 0 else d + rng.randrange(5)
                blocks.append(block)
            pins = rng.sample(range(n), k=len(blocks))
            words = realize(blocks, pins, caps)
            assert audit(words, blocks, pins, caps) == (True, True)
            if trial % 2 == 0:
                assert all(sum(w[q] != "I" for q in range(n) if q not in pins) == c
                           for w, c in zip(words, caps))
    # Conjugate a two-sector frame by CNOT between its spectators.
    # This preserves the pins and creates two additional local conflicts on a cross-sector pair.
    blocks, pins = [range(4), range(4, 8)], [0, 1]
    words = realize(blocks, pins, [0, 1, 1, 1] * 2)
    mixed = []
    for w in words:
        c, t = map(LETTERS.index, w[2:])
        mixed.append(w[:2] + LETTERS[c ^ (t & 2)] + LETTERS[t ^ (c & 1)])
    assert audit(mixed, blocks, pins, [2] * 8) == (False, False)
    print("Checked 120 interleaved layouts with up to five blocks, and a shared-spectator CNOT frame.")


if __name__ == "__main__":
    forest_checks()
    small_pauli_checks()
    mixed_blocks()
