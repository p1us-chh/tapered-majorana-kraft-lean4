# Verification and scope audit

**Haohe Chen · 2 December 2026 · Lean 4.36.0**

This ledger covers the three module directories in this distribution. Each paper theorem has one closed Lean proposition, one proof named `solution` in its module namespace, and one top-level verifier. The correspondence below follows the order of the conjuncts in the source. The paper also prints the declarations directly from the three target files.

## Theorem correspondence

| Paper | Proposition defined in `Target.lean` | Proof in `Proof.lean` | Theorem audited by `#print axioms` in `Verify.lean` |
| --- | --- | --- | --- |
| Theorem 1, residual cost | [`TaperedMajoranaWeight.TaperedMajoranaWeightTarget`](lean/TaperedMajoranaWeight/Target.lean#L13) | [`TaperedMajoranaWeight.solution`](lean/TaperedMajoranaWeight/Proof.lean#L688) | [`taperedmajoranaweight_verified`](lean/TaperedMajoranaWeight/Verify.lean#L6) |
| Theorem 2, labelled budgets | [`DeepDiveExpansionFollowup2.DeepDiveExpansionFollowup2Target`](lean/DeepDiveExpansionFollowup2/Target.lean) | [`DeepDiveExpansionFollowup2.solution`](lean/DeepDiveExpansionFollowup2/Proof.lean#L445) | [`deepdiveexpansionfollowup2_verified`](lean/DeepDiveExpansionFollowup2/Verify.lean#L6) |
| Theorem 3, bilinear requests | [`DeepDiveExpansionFollowup9.DeepDiveExpansionFollowup9Target`](lean/DeepDiveExpansionFollowup9/Target.lean) | [`DeepDiveExpansionFollowup9.solution`](lean/DeepDiveExpansionFollowup9/Proof.lean#L942) | [`deepdiveexpansionfollowup9_verified`](lean/DeepDiveExpansionFollowup9/Verify.lean#L6) |

In the projection column, `W`, `C` and `G₀` stand for the corresponding fully qualified `solution` declarations above. The projections are relative to the indicated applications. The indices, graph and cap in each row are universally quantified unless an existential quantifier is displayed.

| Paper clause | Projection | Hypotheses and exact conclusion |
| --- | --- | --- |
| 1(a), one pin | `(W.1 n p).1` | `n : ℕ`, `p : Fin n`. `HasMinimum (OneParity p) (residualWeight {p}) (forestCost n)`. The pin supplies positivity of `n`. The predicate requires both an exact attaining frame and a lower bound for every competitor. |
| 1(b), full cost | `((W.1 n p).2 v hv).1` | As in 1(a), for every `v : Family n` with `hv : OneParity p v`. `totalWeight v = 2 * n + residualWeight {p} v`. |
| 1(b), exchange | `((W.1 n p).2 v hv).2 hn` | Same `n,p,v,hv`, additionally `hn : 2 ≤ n`. There exists `i : Fin (2*n)` for which `Function.update v i (zAt p)` satisfies `IsFrame` and has strictly smaller `totalWeight` than `v`. The updated frame competes in the unrestricted class. |
| 1(c), spin split | `W.2 u d hu hd p q hpq` | `u d : ℕ`, `0 < u`, `0 < d`, `p q : Fin (u+d)`, `p ≠ q`. `HasMinimum (SpinParities u d p q) (residualWeight {p,q}) (forestCost u + forestCost d)`. Up labels have value less than `2*u`, down labels are their complement. Both pins are deleted for every row. |
| 2(a), feasibility | `(C L hv cap).1` | `{n k : ℕ}`, `L : Layout n k`, `hv : L.Valid`, `cap : Fin (2*n) → ℕ`. `L.Feasible cap ↔ ∀ b, L.kraft cap b ≤ 2`. Each cap belongs to its original label and each comparison is exact in `ℚ`. |
| 2(b), structured witness | `(C L hv cap).2.1 hf` | Same layout and caps, additionally `hf : L.Feasible cap`. One `v : Family n` simultaneously satisfies `L.Meets v cap`, `L.DisjointSpectators v` and `OneConflict v`. The latter counts local anticommutations on the full register. Other competitors may share spectators. |
| 2(c), Pareto frontier | `(C L hv cap).2.2` | Same layout and caps as 2(a). `L.ParetoMinimal cap ↔ ∀ b, L.kraft cap b = 2`. The left side includes feasibility and exact attainment of every cap by **every** frame meeting these caps. |
| 3(a), full request graph | `(G₀ L hv).1 G` | `{n k : ℕ}`, `L : Layout n k`, `hv : L.Valid`, any `G : SimpleGraph (Fin (2*n))`. `CanLocalize L G ↔ PreservesBlocks L G ∧ ∀ b, BlockCriterion L G b`. A single pinned frame must realize all requested edges. Additional local edges are allowed. |
| 3(b), complete request set | `(G₀ L hv).2.1` | Same valid layout. `IsGreatest {c : ℕ \| ∃ v : Family n, L.Pinned v ∧ edgeCount (oneSiteGraph L v) = c} (∑ b, blockMaximum (L.rows b).card)`. The greatest value is attained. Counts are of unordered label pairs. |
| 3(c), threshold | `(G₀ L hv).2.2 h₆ G hG` | Same valid layout, `h₆ : ∀ b, 6 ∣ (L.rows b).card`, `G : InteractionGraph n`, `hG : PreservesBlocks L G`. `(∃ v : Family n, L.Pinned v ∧ 2*n ≤ edgeCount (G ⊓ oneSiteGraph L v)) ↔ HasTriangleFactor G`. The triangles partition every original label, and each is a three-clique in the supplied graph. |

### Definitions controlling the quantifiers

- A word has two Boolean coordinates per qubit. Multiplication modulo scalar phase is binary addition. A family has exactly `2*n` labelled rows on exactly `n` qubits. `IsFrame` means symplectic product one for every two distinct rows. `OneParity` and `SpinParities` include this condition and assert exact phase-free products equal to the specified local `Z` words. For positive `m`, `forestCost m` is $2mh+3(m-3^h)$ with $h=\lfloor\log_3 m\rfloor$. [Weight definitions](lean/TaperedMajoranaWeight/Defs.lean)
- A layout consists of a total block assignment and an injection of block indices into qubit positions. Validity says every block has positive even cardinality. There is no ordering constraint on labels within a general layout. The empty layout on zero qubits is covered by Theorems 2 and 3. All block pins are deleted before testing individual caps. A single generator changes its own parity sector. A within-block pair preserves every sector. [Layout and budget definitions](lean/DeepDiveExpansionFollowup2/Defs.lean)
- Bilinear weight is the support after multiplying the two **original** generators and deleting every pivot. An edge of `oneSiteGraph` requires distinct labels, equal blocks and weight **exactly one**. For two labels the criterion forbids any incident request. For four labels the block criterion is `True`. Otherwise each vertex in the block reaches at most three vertices in `G`, and the assertion “every vertex of this block has exactly one neighbor” must fail. Block preservation makes these connectivity and degree tests internal to the block. The large-block count is $3\lfloor N/3\rfloor+\lfloor(N\bmod3)/2\rfloor$. [Graph definitions](lean/DeepDiveExpansionFollowup9/Defs.lean)
- The formal optimization is finite. Costs and caps are natural numbers, the form is binary, and the Kraft sums are rational. Definitions of sector signs, Hamiltonian coefficients, compilation cost and computational complexity lie outside the three target types. The optional occupation-product development `DeepDiveExpansionFollowup11` is outside the package roots and the theorem ledger. [Lake roots](lakefile.toml)

## Prior art and scope of the refinement

The three pre-lock records, dated 2 December 2026, classify their targets as `OPEN_REFINEMENT`. They record the search terms, positive controls, numerical fingerprints and failures of individual search endpoints. This classification describes what those searches located. The completed proofs are in the corresponding `Proof.lean` files.

| Target | Recorded searches and positive matches | Scope of the paper |
| --- | --- | --- |
| Residual minima | arXiv recovered ternary-tree maps and Pauli partitions. Zenodo returned practical tapering material under the broad query. The OEIS raw, shifted and first-difference checks included full and residual costs. The normalized increment of $R$ is the ternary digit count A081604. A finite balanced-spin match with A284173 diverges at the next term. Mathlib, Formal Conjectures, PhysLean/Physlib and the Erdős catalogue were checked. | Exact attained minima over arbitrary frames with the prescribed local block products, the one-pivot exchange, and additive **residual** cost for two positive blocks. [Search record](lean/TaperedMajoranaWeight/NOVELTY_CHECK.md) |
| Labelled caps | arXiv and Zenodo searches used coding and symplectic terminology. Mathlib already contains a Kraft inequality. The OEIS sorted prefix shares initial terms with A008930 and A298118 and then diverges. Labelled raw, shifted and difference queries had no result on the fallback text endpoint. Canonical forests with multiple roots are in the coding literature. The three problem catalogues were also checked. | The two-root capacity region is realized on the specified qubits with the specified **Pauli products**, simultaneously for every labelled cap. Equality describes the attainable Pareto frontier. [Search record](lean/DeepDiveExpansionFollowup2/NOVELTY_CHECK.md) |
| Bilinear requests | The arXiv Atom endpoint returned HTTP 403. The official HTML searches recovered line-graph, tetron and hexon literature. Narrow Zenodo queries returned no record. The OEIS maximum has the A047242 tail, while the labelled-graph fingerprints gave no text-endpoint hit. Mathlib contains matching and clique theory, and Formal Conjectures contains Tuza's edge-disjoint triangle problem. PhysLean/Physlib and the Erdős catalogue were checked. | A realizability test for arbitrary labelled requests in independent pinned blocks, the sharp additive edge maximum, and the triangle-factor threshold. [Search record](lean/DeepDiveExpansionFollowup9/NOVELTY_CHECK.md) |

Jiang, Kalev, Mruczkiewicz and Neven establish the unrestricted exponential Pauli-weight bound and ternary construction. Sarkar and van den Berg give a local-letter decomposition in Theorem 4.2. Bravyi, Gambetta, Mezzacapo and Temme develop symmetry tapering. Miller et al. use ternary trees and a single local anticommutation to design mappings. These results supply the counting, splitting and physical setting for Theorems 1 and 2. [Jiang et al.](https://doi.org/10.22331/q-2020-06-04-276) · [Sarkar and van den Berg](https://arxiv.org/abs/1909.08123) · [Bravyi et al.](https://arxiv.org/abs/1701.08213) · [Miller et al.](https://doi.org/10.1103/PRXQuantum.4.030314)

Kraft's prefix-code criterion and Heuberger, Krenn and Wagner's analysis of multi-root forests precede the use of the same depth profiles here. Litinski and von Oppen describe four- and six-Majorana encodings. Chapman and Flammia identify the line-graph commutation rule. Triangle-factor hardness is classical. The formal target in Theorem 3(c) is a graph equivalence. [Kraft](https://hdl.handle.net/1721.1/12390) · [Heuberger, Krenn and Wagner](https://doi.org/10.1137/15M1017107) · [Litinski and von Oppen](https://doi.org/10.1103/PhysRevB.97.205404) · [Chapman and Flammia](https://doi.org/10.22331/q-2020-06-04-278) · [Kirkpatrick and Hell](https://doi.org/10.1137/0212040)

Some Scholar searches returned a redirect or a verification page, and several empty OEIS JSON responses required text-endpoint or term-dump checks. The negative findings support a scoped comparison with prior work. They cannot establish priority by exhaustive exclusion.

## Reproduction record

The source inventory counts physical lines, including comments and blank lines. Theorems 1–3 are the only numbered mathematical results in the manuscript.

| Module | Defs | SanityCheck | Target | Proof | Verify | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| TaperedMajoranaWeight | 91 | 73 | 23 | 699 | 9 | 895 |
| DeepDiveExpansionFollowup2 | 62 | 110 | 18 | 468 | 10 | 668 |
| DeepDiveExpansionFollowup9 | 69 | 130 | 25 | 947 | 10 | 1,181 |
| **Total** | **222** | **313** | **66** | **2,114** | **29** | **2,744** |

The package pins Lean `v4.36.0` (release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The manifest fixes all nine dependency revisions. The default library compiles the definitions, sanity checks, targets and proofs of the three modules. Run the three verifier files explicitly to obtain the transitive axiom reports. [Toolchain](lean-toolchain) · [Manifest](lake-manifest.json)

### Kernel and source-integrity checks

The reproduction began with no `.lake` directory in this package. `lake exe cache get` materialized the nine pinned Git dependencies and decompressed 9,116 cached dependency files. All nine checkout revisions matched the manifest. There were no project object files to reuse. `lake build` then compiled the twelve local roots and finished successfully (6,440 Lake jobs, including dependencies). The build and the three verifier runs emitted zero Lean warnings and zero Lean errors.

| Command, run at the package root | Exit status | Transitive axioms reported |
| --- | ---: | --- |
| `lake env lean lean/TaperedMajoranaWeight/Verify.lean` | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lake env lean lean/DeepDiveExpansionFollowup2/Verify.lean` | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lake env lean lean/DeepDiveExpansionFollowup9/Verify.lean` | 0 | `[propext, Classical.choice, Quot.sound]` |

The verifier declarations have file-local visibility under Lean's `module` header. With the command paths above, Lean printed the following full kernel names. The proof declarations in the correspondence table are available through the module imports.

```text
_private.lean.TaperedMajoranaWeight.Verify.0.taperedmajoranaweight_verified
_private.lean.DeepDiveExpansionFollowup2.Verify.0.deepdiveexpansionfollowup2_verified
_private.lean.DeepDiveExpansionFollowup9.Verify.0.deepdiveexpansionfollowup9_verified
```

A whole-token scan of all 15 distributed Lean files found zero occurrences of `sorry`, `admit`, `sorryAx` or custom `axiom` declarations. The scan also found zero uses of `unsafe`, `extern`, `implemented_by`, `native_decide`, `trustCompiler` or `ofReduceBool`. The kernel output independently confirms the complete dependency set of each theorem. `propext` is propositional extensionality, `Classical.choice` is choice, and `Quot.sound` is quotient soundness.

SHA-256 hashes of all 15 Lean files, three novelty records, three Python scripts, the toolchain pin, Lake configuration and manifest agreed across the run. For each module, the five original locked module inputs (novelty report, definitions, sanity checks, target and verifier) matched the originating lock record. All three proof files also matched the originating proof sources byte for byte. The standalone Lake configuration selects exactly the roots needed for this release.

| Module | SHA-256 of the distributed `Proof.lean` |
| --- | --- |
| TaperedMajoranaWeight | `28f19f4c63157d8ee2dc22793c97ca9bf34142b4a3ca040da880fb0d3346c2d1` |
| DeepDiveExpansionFollowup2 | `50ff9eb49ec5b9766c445d1c623259d72d163dc4854476c1e3ab04fa8c5c4ccc` |
| DeepDiveExpansionFollowup9 | `d9882a181e0cbdbc1c40ca4576312d27a4914ff7ef0f77d778ee2f9881dc64ef` |

### Independent finite checks

All three distributed `explore.py` programs ran from the package root using Python 3.13.16 and Z3 5.4.1. Each exited with status zero. The one-pin residual totals through seven modes were $0,3,6,11,16,21,26$. The labelled-budget script compared 46,148 sorted budgets against forest enumeration and checked 120 feasible and 201 infeasible block-budget multisets by a direct solver. For one six-label block the graph script found 541 realizable request graphs among 32,768. For eight labels it found a maximum of seven edges over 1,120 decompositions of the residual space. These computations are independent of the proof terms. The full two-spin cost tested through seven modes has finite-search status. [Weight search](lean/TaperedMajoranaWeight/explore.py) · [Budget search](lean/DeepDiveExpansionFollowup2/explore.py) · [Graph search](lean/DeepDiveExpansionFollowup9/explore.py)

## Manuscript and metadata checks

The two-pass pdfLaTeX build produced eight A4 pages. The final log contained zero errors, warnings, overfull boxes or underfull boxes. The extracted text contained zero unresolved `??` markers. All eight pages were rendered and visually inspected, including the forest and triangle diagram, the audit table, the target listings and the nine linked bibliography entries. A source comparison matched each of the three appendix listings verbatim to its distributed `Target.lean` declaration. Direct evaluation of the four displayed small frames confirmed their block products, anticommutation conditions and stated support or edge counts. [Manuscript](paper/main.tex) · [Verified PDF](paper/tapered-majorana-kraft-lean4.pdf)

The PDF is 395,146 bytes. Its SHA-256 digest is `ec5c08ec8ee8298f5da70c784d10f583856b7931725e6e5798535fcb040aff4a`.

The citation file passed the official CFF 1.2.0 JSON Schema after YAML parsing. The Zenodo file passed the deposit metadata schema used for GitHub releases. The preprint title and author agree across the PDF and both metadata records. [CFF schema](https://raw.githubusercontent.com/citation-file-format/citation-file-format/1.2.0/schema.json) · [Zenodo schema](https://github.com/zenodo/zenodo/blob/master/zenodo/modules/deposit/jsonschemas/deposits/records/legacyrecord.json)
