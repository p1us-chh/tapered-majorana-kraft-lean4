"""Exact checks for one-qubit Majorana bilinears in fixed parity sectors."""

from functools import cache, reduce
from itertools import combinations
from math import comb, prod
from operator import xor

import z3


def components(labels, edges):
    neighbors = {i: set() for i in labels}
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    remaining = set(labels)
    parts = []
    while remaining:
        reached = set()
        stack = [min(remaining)]
        while stack:
            i = stack.pop()
            if i not in reached:
                reached.add(i)
                stack.extend(neighbors[i] - reached)
        parts.append(tuple(sorted(reached)))
        remaining -= reached
    return parts


def allowed(labels, edges):
    if len(labels) == 2:
        return not edges
    if len(labels) == 4:
        return True
    sizes = [len(part) for part in components(labels, edges)]
    return max(sizes) <= 3 and any(k != 2 for k in sizes)


def parity(words):
    xs, zs = zip(*words)
    return reduce(xor, xs), reduce(xor, zs)


def bracket(left, right):
    x, z = left
    y, w = right
    return ((x & w).bit_count() + (z & y).bit_count()) % 2


def encode_block(labels, edges):
    """Paired Jordan--Wigner modes, a parity pivot, then triple expansions."""
    assert allowed(labels, edges)
    if len(labels) == 4:
        groups = [tuple(labels[:3]), (labels[3],)]
    else:
        parts = components(labels, edges)
        groups = [(i,) for part in parts if len(part) == 2 for i in part]
        groups += [part for part in parts if len(part) != 2]
    pivot = len(groups) // 2 - 1
    tail = pivot + 1
    lower = (1 << pivot) - 1
    words = {}
    for index, group in enumerate(groups):
        mode = index // 2
        x = 1 << mode
        z = x - 1 + (index % 2) * x
        # Conjugate by all CNOTs with target pivot and control below it.
        x ^= ((x & lower).bit_count() % 2) << pivot
        if z & (1 << pivot):
            z ^= lower
        if len(group) == 1:
            words[group[0]] = x, z
        else:
            for i, letter in zip(group, (1, 3, 2), strict=True):
                words[i] = x | ((letter & 1) << tail), z | ((letter >> 1) << tail)
            tail += 1
    assert tail == len(labels) // 2
    return pivot, words


def build_frame(blocks, requested):
    words = {}
    pins = []
    prefix = offset = 0
    for labels in blocks:
        edges = [e for e in requested if e[0] in labels and e[1] in labels]
        pivot, block = encode_block(labels, edges)
        for i, (x, z) in block.items():
            words[i] = x << offset, (z << offset) | prefix
        pins.append(pivot + offset)
        prefix |= 1 << pins[-1]
        offset += len(labels) // 2
    # Direct check in the original register, before deleting any sites.
    assert all(bracket(words[i], words[j]) == 1 for i, j in combinations(words, 2))
    for labels, p in zip(blocks, pins, strict=True):
        assert parity(words[i] for i in labels) == (0, 1 << p)
    local = set()
    for block in blocks:
        for i, j in combinations(sorted(block), 2):
            x, z = parity([words[i], words[j]])
            assert x & prefix == 0
            if ((x | z) & ~prefix).bit_count() == 1:
                local.add((i, j))
    assert set(requested) <= local
    return words, pins, local


def count_bound(size):
    if size == 2:
        return 0
    if size == 4:
        return 6
    triples, rest = divmod(size, 3)
    return 3 * triples + rest // 2


def profile_checks():
    maxima = []
    checked = 0
    for size in range(2, 25, 2):
        labels = tuple(range(size))
        if size <= 4:
            requests = list(combinations(labels, 2)) if size == 4 else []
            _, _, local = build_frame([labels], requests)
            maxima.append(len(local))
            continue
        upper = best_witness = 0
        for t in range(size // 3 + 1):
            for s in range((size - 3 * t) // 2 + 1):
                u = size - 3 * t - 2 * s
                if t + u == 0:
                    continue
                edges = [e for j in range(t) for e in combinations(range(3*j, 3*j+3), 2)]
                edges += [(i, i+1) for i in range(3*t, 3*t + 2*s, 2)]
                _, _, local = build_frame([labels], edges)
                upper = max(upper, 3 * t + s)
                best_witness = max(best_witness, len(local))
                checked += 1
        assert best_witness == upper == count_bound(size)
        maxima.append(upper)
    assert maxima[:7] == [0, 6, 6, 7, 9, 12, 13]
    print(f"Pauli frames checked for {checked} large-block component profiles through 24 labels")
    print("Maximum counts, 1..12 modes:", maxima)
    for data in (maxima[:7], maxima[2:10]):
        print("OEIS raw, minus one, differences:", data, [v-1 for v in data],
              [b-a for a, b in zip(data, data[1:])])


@cache
def decompositions(qubits):
    """All unordered decompositions into orthogonal single-qubit Pauli planes."""
    mask = (1 << qubits) - 1

    def symp(v, w):
        return bracket((v & mask, v >> qubits), (w & mask, w >> qubits))

    nonzero = range(1, 1 << (2 * qubits))
    planes = sorted({tuple(sorted((v, w, v ^ w))) for v, w in combinations(nonzero, 2)
                     if symp(v, w)})
    perpendicular = {
        p: {q for q in planes if p < q and all(not symp(v, w) for v in p[:2] for w in q[:2])}
        for p in planes
    }

    def extend(chosen, options):
        if len(chosen) == qubits:
            yield frozenset(v for p in chosen for v in p)
        else:
            for p in options:
                yield from extend([*chosen, p], options & perpendicular[p])

    return tuple(extend([], set(planes)))


def subgraphs(masks):
    found = set()
    for mask in masks:
        sub = mask
        while True:
            found.add(sub)
            if sub == 0:
                break
            sub = (sub - 1) & mask
    return found


def partitions(labels):
    """Enumerate partitions into sets of size one, two, or three exactly once."""
    if not labels:
        yield ()
        return
    first, *rest = labels
    for k in range(3):
        for extra in combinations(rest, k):
            for tail in partitions([i for i in rest if i not in extra]):
                yield ((first, *extra), *tail)


def graph_predictions(block, edge_index):
    if len(block) == 2:
        return {0}
    if len(block) == 4:
        return subgraphs([sum(1 << edge_index[e] for e in combinations(block, 2))])
    cliques = []
    for parts in partitions(block):
        if any(len(p) != 2 for p in parts):
            cliques.append(sum(1 << edge_index[e] for p in parts for e in combinations(p, 2)))
    return subgraphs(cliques)


def feasible_graph_counts(modes):
    # Expose the component at label zero: singleton, edge, or one of four
    # connected graphs on a labelled triple. Then remove the perfect matchings.
    small_components = [1, 1, 2]
    for m in range(3, 2 * modes + 1):
        small_components.append(small_components[m-1] + (m-1) * small_components[m-2]
                                + 4 * comb(m-1, 2) * small_components[m-3])
    return [1, 64][:modes] + [small_components[m] - prod(range(1, m, 2))
                              for m in range(6, 2 * modes + 1, 2)]


def sector_enumeration(sizes, all_graphs=False):
    blocks = []
    pos = 0
    for size in sizes:
        blocks.append(tuple(range(pos, pos + size)))
        pos += size
    words, pins, _ = build_frame(blocks, [])
    sites = [q for q in range(pos // 2) if q not in pins]
    bases = decompositions(len(sites))
    assert len(bases) == (1, 1, 10, 1120)[len(sites)]
    edges = [e for block in blocks for e in combinations(block, 2)]

    def compact(bits):
        return sum(((bits >> q) & 1) << j for j, q in enumerate(sites))

    vectors = []
    for i, j in edges:
        x, z = parity([words[i], words[j]])
        vectors.append(compact(x) | (compact(z) << len(sites)))
    visible = {sum(1 << j for j, v in enumerate(vectors) if v in basis) for basis in bases}
    maximum = max(m.bit_count() for m in visible)
    assert maximum == sum(map(count_bound, sizes))
    for m in visible:
        local = [e for j, e in enumerate(edges) if (m >> j) & 1]
        assert all(allowed(b, [e for e in local if e[0] in b]) for b in blocks)
    print(f"Block sizes {sizes}: {len(bases)} Pauli-plane decompositions, "
          f"{len(visible)} distinct local graphs, maximum {maximum}")
    # Compare the two complete sets of feasible graphs. This also covers negative
    # instances without iterating through 2^28 separate requests on eight labels.
    feasible = subgraphs(visible)
    edge_index = {e: j for j, e in enumerate(edges)}
    predicted_masks = {0}
    for block in blocks:
        one_block = graph_predictions(block, edge_index)
        predicted_masks = {a | b for a in predicted_masks for b in one_block}
    assert feasible == predicted_masks
    counts = feasible_graph_counts(max(sizes) // 2)
    assert len(feasible) == prod(counts[m // 2 - 1] for m in sizes)
    print(f"  Exactly {len(feasible)} of {1 << len(edges)} within-block requests feasible")
    if not all_graphs:
        return
    factors = []
    if sizes == (6,):
        for rest in combinations(range(1, 6), 2):
            first = {0, *rest}
            factors.append(sum(1 << j for j, (a, b) in enumerate(edges)
                               if (a in first) == (b in first)))
    for m in range(1 << len(edges)):
        requested = [e for j, e in enumerate(edges) if (m >> j) & 1]
        predicted = all(allowed(b, [e for e in requested if e[0] in b]) for b in blocks)
        assert predicted == (m in feasible)
        if predicted:
            build_frame(blocks, requested)
        if factors:
            best = max((m & g).bit_count() for g in visible)
            assert (best >= 6) == any((m & f) == f for f in factors)
    print("  Direct connected-component test and construction checked for every feasible request")


def arithmetic_checks():
    n, t, s, u = z3.Ints("N triples edges isolated")
    bound = 3 * (n / 3) + (n % 3) / 2
    valid = z3.And(t >= 0, s >= 0, u >= 0, n == 3*t + 2*s + u,
                   n >= 6, n % 2 == 0, t + u > 0)
    queries = [
        z3.And(valid, 3*t + s > bound),
        z3.And(valid, 3*t + s == n, z3.Or(s != 0, u != 0)),
        z3.And(n >= 6, n % 2 == 0, t == n / 3, s == (n % 3) / 2, u == n % 3 - 2*s,
               z3.Not(valid)),
    ]
    for query in queries:
        solver = z3.Solver()
        solver.add(query)
        assert solver.check() == z3.unsat
    print("Z3 found no counterexample to the upper bound, saturation, or attaining profiles")


def direct_frame_checks():
    """Solve for the full six Majorana words, with no choice of tree or sector basis."""
    n = 3
    x = [z3.BitVec(f"x{i}", n) for i in range(2*n)]
    z = [z3.BitVec(f"z{i}", n) for i in range(2*n)]
    solver = z3.Solver()
    solver.add(reduce(xor, x) == 0, reduce(xor, z) == 1)
    for i, j in combinations(range(2*n), 2):
        conflicts = (x[i] & z[j]) ^ (z[i] & x[j])
        solver.add(reduce(xor, [z3.Extract(q, q, conflicts) for q in range(n)]) == 1)
    tests = [
        ("two triangles", [*combinations(range(3), 2), *combinations(range(3, 6), 2)], z3.sat),
        ("two disjoint edges", [(0, 1), (2, 3)], z3.sat),
        ("perfect matching", [(0, 1), (2, 3), (4, 5)], z3.unsat),
        ("three-edge star", [(0, 1), (0, 2), (0, 3)], z3.unsat),
        ("three-edge path", [(0, 1), (1, 2), (2, 3)], z3.unsat),
    ]
    for name, edges, expected in tests:
        solver.push()
        for i, j in edges:
            support = ((x[i] ^ x[j]) | (z[i] ^ z[j])) & ~1
            solver.add(support != 0, support & (support - 1) == 0)
        result = solver.check()
        assert result == expected, (name, result)
        print(f"Full-register Z3, {name}: {result}")
        solver.pop()


if __name__ == "__main__":
    profile_checks()
    arithmetic_checks()
    direct_frame_checks()
    for sizes in [(2,), (4,), (6,), (8,), (2, 6), (4, 4), (4, 6)]:
        sector_enumeration(sizes, all_graphs=sizes in [(2,), (4,), (6,), (2, 6), (4, 4)])
    print("Feasible labelled graph counts from the component recurrence:", feasible_graph_counts(7))
