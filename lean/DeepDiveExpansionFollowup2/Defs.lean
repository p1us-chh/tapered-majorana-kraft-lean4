module

public import TaperedMajoranaWeight.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Image

@[expose] public section

namespace DeepDiveExpansionFollowup2

open TaperedMajoranaWeight

/-- Assign each of the labelled Majoranas to one parity block and each block to a distinct qubit. -/
structure Layout (n k : ℕ) where
  block : Fin (2 * n) → Fin k
  pivot : Fin k ↪ Fin n

abbrev Budget (n : ℕ) := Fin (2 * n) → ℕ

def Layout.rows {n k} (L : Layout n k) (b : Fin k) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i => L.block i = b

/-- Each block contains the two generators of a positive number of modes, up to relabelling. -/
def Layout.Valid {n k} (L : Layout n k) : Prop :=
  ∀ b, 0 < (L.rows b).card ∧ (L.rows b).card % 2 = 0

def Layout.pins {n k} (L : Layout n k) : Finset (Fin n) :=
  Finset.univ.map L.pivot

/-- Support of the action between parity sectors, after deleting all designated pivot sites. -/
def Layout.residualSites {n k} (L : Layout n k) (w : Pauli n) : Finset (Fin n) :=
  support w \ L.pins

def Layout.Pinned {n k} (L : Layout n k) (v : Family n) : Prop :=
  IsFrame v ∧ ∀ b, parity v (L.rows b) = zAt (L.pivot b)

/-- A competing frame may use every spectator in every block. Each cap stays with its label. -/
def Layout.Meets {n k} (L : Layout n k) (v : Family n) (cap : Budget n) : Prop :=
  L.Pinned v ∧ ∀ i, (L.residualSites (v i)).card ≤ cap i

def Layout.Feasible {n k} (L : Layout n k) (cap : Budget n) : Prop :=
  ∃ v, L.Meets v cap

def Layout.kraft {n k} (L : Layout n k) (cap : Budget n) (b : Fin k) : ℚ :=
  ∑ i ∈ L.rows b, (1 / 3 : ℚ) ^ cap i

/-- A feasible profile is minimal if every frame within its caps attains every cap exactly. -/
def Layout.ParetoMinimal {n k} (L : Layout n k) (cap : Budget n) : Prop :=
  L.Feasible cap ∧ ∀ v, L.Meets v cap → ∀ i, (L.residualSites (v i)).card = cap i

def Layout.DisjointSpectators {n k} (L : Layout n k) (v : Family n) : Prop :=
  ∀ i j, L.block i ≠ L.block j → Disjoint (L.residualSites (v i)) (L.residualSites (v j))

/-- Sites whose two local Pauli letters anticommute. -/
def conflicts {n} (u v : Pauli n) : Finset (Fin n) :=
  Finset.univ.filter fun q => ((u.x q && v.z q) != (u.z q && v.x q)) = true

/-- Each pair of generators anticommutes at exactly one site of the full register. -/
def OneConflict {n} (v : Family n) : Prop :=
  ∀ i j, i ≠ j → (conflicts (v i) (v j)).card = 1

end DeepDiveExpansionFollowup2
