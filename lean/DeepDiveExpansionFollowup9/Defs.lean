module

public import DeepDiveExpansionFollowup2.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace DeepDiveExpansionFollowup9

open TaperedMajoranaWeight DeepDiveExpansionFollowup2

/-- Vertices label individual Majorana generators. Each edge requests one unordered bilinear. -/
abbrev InteractionGraph (n : ℕ) := SimpleGraph (Fin (2 * n))

/-- Number of nonidentity Pauli letters after multiplying the two generators and
deleting every parity pivot. For two different labels in one block this is the
Pauli weight of the bilinear acting in the fixed sector. -/
def pairWeight {n k : ℕ} (L : Layout n k) (v : Family n) (i j : Fin (2 * n)) : ℕ :=
  (L.residualSites (parity v {i, j})).card

/-- All parity-preserving pairs of distinct labels acting on exactly one residual qubit. -/
def oneSiteGraph {n k : ℕ} (L : Layout n k) (v : Family n) : InteractionGraph n where
  Adj i j := i ≠ j ∧ L.block i = L.block j ∧ pairWeight L v i j = 1
  symm := ⟨fun i j h => ⟨h.1.symm, h.2.1.symm, by
    unfold pairWeight
    rw [Finset.pair_comm j i]
    exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n k : ℕ} (L : Layout n k) (v : Family n) : DecidableRel (oneSiteGraph L v).Adj := by
  unfold oneSiteGraph
  infer_instance

/-- One common encoding must realize every request. Extra local pairs are allowed. -/
def CanLocalize {n k : ℕ} (L : Layout n k) (G : InteractionGraph n) : Prop :=
  ∃ v : Family n, L.Pinned v ∧ G ≤ oneSiteGraph L v

def PreservesBlocks {n k : ℕ} (L : Layout n k) (G : InteractionGraph n) : Prop :=
  ∀ i j, G.Adj i j → L.block i = L.block j

/-- Every vertex of this block is incident to exactly one requested edge. -/
def IsPerfectMatchingOn {n k : ℕ} (L : Layout n k) (G : InteractionGraph n) (b : Fin k) : Prop :=
  ∀ i ∈ L.rows b, ∃! j, G.Adj i j

/-- Graph criterion for one block, applied when all requests preserve the block parities.
A two-label block has only its scalar parity. A four-label block admits all six pairs. -/
def BlockCriterion {n k : ℕ} (L : Layout n k) (G : InteractionGraph n) (b : Fin k) : Prop :=
  let size := (L.rows b).card
  if size = 2 then ∀ i ∈ L.rows b, ∀ j, ¬ G.Adj i j
  else if size = 4 then True
  else (∀ i ∈ L.rows b, Nat.card {j // G.Reachable i j} ≤ 3) ∧ ¬ IsPerfectMatchingOn L G b

/-- Count unordered labelled bilinears once, even if two label pairs have the same
Pauli action on the sector. -/
noncomputable def edgeCount {n : ℕ} (G : InteractionGraph n) : ℕ :=
  Nat.card G.edgeSet

/-- Sharp count for a complete interaction graph on a single positive even block. -/
def blockMaximum (size : ℕ) : ℕ :=
  if size = 2 then 0 else if size = 4 then 6 else 3 * (size / 3) + (size % 3) / 2

/-- A spanning partition into vertex-disjoint triangles of the requested graph. -/
def HasTriangleFactor {n : ℕ} (G : InteractionGraph n) : Prop :=
  ∃ parts : Finset (Finset (Fin (2 * n))),
    (∀ s ∈ parts, G.IsNClique 3 s) ∧ ∀ i, ∃! s, s ∈ parts ∧ i ∈ s

end DeepDiveExpansionFollowup9
