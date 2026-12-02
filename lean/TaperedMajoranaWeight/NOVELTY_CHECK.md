# Tapered Majorana weight

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Quantum chemistry and binary symplectic coding
- **Date checked**: 2026-12-02, Asia/Shanghai

## The refinement

Consider all \(2n\) pairwise anticommuting phase-free Pauli words on \(n\) qubits. The cost is the sum of their support sizes. Fixing the product of an even block to a one-site Pauli permits choosing a local \(Z\) axis at that site without changing any support. In the spin case the two products occupy distinct sites. Their product has weight two. Each Majorana changes its own parity sector, so its **residual weight** measures the support of the inter-sector action on the remaining coordinates.

For \(m\ge1\), set \(h=\lfloor\log_3 m\rfloor\) and \(R(m)=2mh+3(m-3^h)\). The Lean target asks for an attaining frame and a lower bound over **all** frames in each case.

- One parity site gives minimum residual cost \(R(n)\). Every feasible frame has full cost \(2n\) plus its residual cost. At \(n\ge2\), replacing one generator with total parity yields a strictly lighter unrestricted frame.
- With \(u,d>0\) modes in the two spin blocks, the minimum residual cost is \(R(u)+R(d)\), including when both blocks use the same spectator coordinates in a competing frame.

## Literature search

All probe invocations used `uv run python scripts/novelty_probe.py`. The searches used the chemistry terms *fermion-to-qubit mapping*, *tapering*, *spin parity* and *symmetry-adapted encoding*, the algebraic terms *Majorana frame*, *anticommuting Paulis*, *symplectic code* and *Clifford generators*, and the coding terms *reserved codeword*, *Huffman tree* and *external path length*.

| Source | Queries and outcome |
| --- | --- |
| arXiv probe | `"ternary trees" Majorana` returned Jiang et al. and two related papers. `"anticommuting Paulis"` returned Sarkar and van den Berg. `fermion-to-qubit "Pauli weight"` returned optimization and enumeration papers. The strict conjunctions `"ternary tree" parity Majorana`, `"fermionic parity" "Pauli weight"` and `anticommuting "Pauli strings" ternary` returned zero entries. |
| Zenodo probe | `"spin parity" "Pauli weight"`, `"ternary tree" Majorana`, `anticommuting "Pauli weight"` and `"symplectic code" Majorana` each returned zero records. The broad `fermion-to-qubit tapering` query returned 7,264 records. The leading relevant result was Azariah's computational guide, which covers encodings and practical tapering. [Zenodo record](https://zenodo.org/records/20148795) |
| Web, Scholar and MathOverflow | Web searches combined single-site parity, optimal Majorana weight, spin-resolved tapering, prescribed codewords and ternary Huffman trees. The direct Scholar queries `Majorana parity Pauli weight tapering` and `anticommuting Pauli strings parity weight` produced no extractable listings. MathOverflow's search API returned zero items for `anticommuting Pauli weight`. |

The closest results establish several ingredients.

- Jiang, Kalev, Mruczkiewicz and Neven construct ternary-tree generators and prove the unrestricted average-weight bound \(\log_3(2n)\). Their product-state argument bounds the sum of \(3^{-w}\) for anticommuting strings. Qiskit Fermions also identifies total parity with the omitted tree leg and gives examples where its weight varies. [Jiang et al., Theorem 1](https://arxiv.org/pdf/1910.10746), [Qiskit Fermions, total parity](https://qiskit.github.io/qiskit-fermions/dev/guides/mappers.html)
- Sarkar and van den Berg, Theorem 4.2, partition a maximal anticommuting family by its letter at one coordinate. Their theorem already gives the within-class anticommutation and cross-class commutation used in the one-parity split. The objective here is the sharp sum of residual weights. [Anticommuting structure theorem](https://arxiv.org/pdf/1909.08123)
- Bravyi, Gambetta, Mezzacapo and Temme use symmetries to remove qubits in fermionic simulation. Miller et al. construct product-preserving mappings for hardware connectivity. Li et al. apply ternary Huffman coding to a Hamiltonian-coefficient-weighted objective. These supply precedents for tapering and tree design. [Bravyi et al.](https://arxiv.org/abs/1701.08213), [Bonsai](https://doi.org/10.1103/PRXQuantum.4.030314), [Huffman-code-based transformation](https://doi.org/10.1088/0256-307X/42/10/100001)

## Why the proposed bounds are sharp

Pairing a generator with its block product counts an odd number of anticommutations. Pairing it with the other spin product counts an even number. Thus its own pivot carries \(X\) or \(Y\), and the opposite pivot carries \(I\) or \(Z\). Within either own-letter class the deleted sites commute, so the residual words still anticommute pairwise.

On \(r\) remaining sites, a word of weight \(\ell\) is compatible with \(3^{r-\ell}\) choices of local measurement axes. Two anticommuting words cannot both agree with the same choice. Hence the \(2m\) residual lengths in a block satisfy \(\sum_i3^{-\ell_i}\le2\). The integer-length inequality \(3^{h-\ell}\ge 1-2(\ell-h)/3\) gives \(\sum_i\ell_i\ge R(m)\) after summation. Applying this separately to each spin block allows arbitrary overlap of their residual supports.

Start with \(X,Y\) at the pivot. On a fresh qubit replace a shortest word by three copies carrying \(X,Y,Z\) there, padding the other words by \(I\). The three copies have the same product modulo phase as the old word. After filling both ternary roots to depth \(h\), splitting \(m-3^h\) leaves attains \(R(m)\) using exactly \(m-1\) spectator qubits. For two spins use disjoint spectator sets and put \(Z\) on the other pivot of every generator of one block. This supplies all cross-spin anticommutations and preserves both block products. For the strict one-site penalty, \(Z_p\) anticommutes with every generator. Only \(X_p,Y_p\) can have weight one, so a heavier generator is available for the exchange at \(n\ge2\).

## Exact finite search

Run `uv run python lean/TaperedMajoranaWeight/explore.py --max-n 7 --witnesses`. The spin entries in each row are ordered by \(u=1,\ldots,\lfloor n/2\rfloor\), with \(d=n-u\). Exchanging the two spins preserves both objectives. Two nonempty spins first occur at \(n=2\).

| Modes | Unrestricted full | One full | One residual | Two full, by split | Two residual, by split |
| ---: | ---: | ---: | ---: | --- | --- |
| 1 | 2 | 2 | 0 | — | — |
| 2 | 6 | 7 | 3 | 6 | 0 |
| 3 | 11 | 12 | 6 | 11 | 3 |
| 4 | 16 | 19 | 11 | 16, 18 | 6, 6 |
| 5 | 22 | 26 | 16 | 23, 23 | 11, 9 |
| 6 | 29 | 33 | 21 | 30, 30, 30 | 16, 14, 12 |
| 7 | 36 | 40 | 26 | 37, 37, 37 | 21, 19, 17 |

Python checks every witness's pairwise anticommutations, block products and costs directly from its Pauli letters. Z3 excludes every cheaper nonnegative integer length histogram under the measurement-axis counting inequalities. For the unrestricted problem the capacity is one. For residuals it is two per block. The earlier direct row-wise Z3 solver independently reproduced the entries through three modes.

For the full two-spin cost, the script also exhausts possible improvements over the constructed witness. If \(V\) is the square frame matrix and \(G=I+\mathbf1\mathbf1^\top\), then \(G^{-1}=G\) over \(\mathbb F_2\) and \(VJV^\top=G\) is equivalent to \(V^\top G V=J\). The two pivot \(x\)-columns are block indicators. Within each spin the search quotients row permutations and the pivot \(X/Y\) swap. It enumerates the remaining mutually orthogonal symplectic planes once up to qubit order and local Pauli-axis choice. Each spectator plane has two even columns with odd intersection and hence costs at least three. Up to seven modes the full minima equal \(2(u+d)+R(u)+R(d)+2\min(u,d)\). This last observation has finite-search status.

## OEIS fingerprints

Ran the `oeis` probe on each raw sequence below, its termwise shift by \(-1\), and its first differences. “Balanced” takes \(u=\lfloor n/2\rfloor\), \(d=\lceil n/2\rceil\). “All splits” concatenates the table rows in the stated order. The probe raises an exception on the API's JSON `null` for empty searches. To resolve those responses and handle signs exactly, the same 21 fingerprints were checked as comma-delimited contiguous strings in all 402,218 records of the 2026-12-01 OEIS term dump. The counts below refer to the terms in that dump. [OEIS terms](https://oeis.org/stripped.gz), [OEIS sequence names](https://oeis.org/names.gz)

| Fingerprint | Raw matches | Shifted matches | Difference matches |
| --- | ---: | ---: | ---: |
| Unrestricted full | 0 | 0 | 160 |
| One full | 0 | 0 | 131 |
| One residual | 0 | 0 | 154 |
| Two full, balanced | 0 | 0 | 77 |
| Two residual, balanced | 1 | 0 | 379 |
| Two full, all splits | 0 | 0 | 0 |
| Two residual, all splits | 0 | 0 | 0 |

The one raw match, A284173, contains \(0,3,6,9,12,17\) at indices 18–23. Its next term is 20. A separate witness and Z3 lower bound give 22 for the balanced \(4+4\) residual. There is also a genuine coding match. The proposed forest formula satisfies \((R(n+1)-R(n)-1)/2=\lfloor\log_3 n\rfloor+1\) for \(n\ge1\). The normalized 28-term probe returned A081604, the ternary digit count, and A080342. The ternary arithmetic is established prior art. [A284173 terms](https://oeis.org/A284173/b284173.txt), [A081604](https://oeis.org/A081604), [A080342](https://oeis.org/A080342)

## Formal libraries and problem repositories

- The `mathlib` probe on local Mathlib v4.36.0 returned zero lines for `(?i)majorana|parity.?taper|pauli.?weight|fermion.to.qubit|ternary.?huffman`. A positive control found 25 `symplecticGroup` lines, including the general matrix group. [Mathlib symplectic group](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/LinearAlgebra/SymplecticGroup.lean)
- Searched the Lean sources for Majorana, Pauli weight, tapering, fermion-to-qubit, spin parity, anticommuting Pauli strings and ternary trees. DeepMind's 2,218 Lean files yielded zero hits. PhysLean/Physlib's 1,710 Lean files yielded eight text hits including neutrino physics and anticommutation of the three single-site Pauli matrices. [Formal Conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5), [Physlib snapshot](https://github.com/leanprover-community/physlib/tree/74dc1613b0d09d41deea6675c12799c51872b503)
- The live Erdős Problems searches for `Majorana`, `Pauli`, `ternary tree` and `symplectic code` each returned “No results found.” The community data file also returned zero matches for the specialist terms. [Erdős Problems search](https://www.erdosproblems.com/search/Majorana), [community catalogue snapshot](https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml)

## Verdict

The search found prior art for the ternary construction, the local Pauli partition, the unrestricted weight bound and the ternary digit sequence. It located no statement of these sharp parity-constrained minima over arbitrary symplectic frames, in particular the residual additivity for every positive spin split. This supports the scoped `OPEN_REFINEMENT` classification. The general Lean proof is reserved for Phase B.
