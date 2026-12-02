module

import DeepDiveExpansionFollowup2.Defs
import TaperedMajoranaWeight.Proof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DeepDiveExpansionFollowup2.Sanity

open TaperedMajoranaWeight

private inductive Letter where
  | I | X | Y | Z
  deriving DecidableEq

open Letter

private def word {n} (s : Fin n → Letter) : Pauli n where
  x q := decide (s q = X ∨ s q = Y)
  z q := decide (s q = Z ∨ s q = Y)

private def single {n : ℕ} (p : Fin n) : Layout n 1 where
  block _ := 0
  pivot := ⟨fun _ => p, fun {_ _} _ => Subsingleton.elim _ _⟩

/-- Two budgets with the same total and maximum can lie on opposite sides of capacity. -/
private def tight : Budget 3 := ![0, 1, 1, 2, 2, 2]
private def crowded : Budget 3 := ![0, 0, 2, 2, 2, 2]

example : (∑ i, tight i) = (∑ i, crowded i) ∧
    (single (0 : Fin 3)).kraft tight 0 = 2 ∧
    (single (0 : Fin 3)).kraft crowded 0 = 22 / 9 := by
  norm_num [Layout.kraft, Layout.rows, single, tight, crowded, Fin.sum_univ_succ]

example : (single (0 : Fin 3)).Feasible tight := by
  refine ⟨![word ![X,I,I], word ![Y,X,I], word ![Y,Y,I],
            word ![Y,Z,X], word ![Y,Z,Y], word ![Y,Z,Z]], ?_⟩
  unfold Layout.Meets Layout.Pinned
  decide

/-- An independent exclusion from the earlier one-pivot minimum. -/
example : ¬ (single (0 : Fin 2)).Feasible (fun _ => 0) := by
  rintro ⟨v, ⟨hf, hp⟩, hc⟩
  have rows : (single (0 : Fin 2)).rows 0 = Finset.univ := by decide
  have pivot : (single (0 : Fin 2)).pivot 0 = 0 := by decide
  have hOne : OneParity (0 : Fin 2) v := ⟨hf, by simpa only [rows, pivot] using hp 0⟩
  have lower := ((TaperedMajoranaWeight.solution.1 2 0).1.2 v hOne)
  have pins : (single (0 : Fin 2)).pins = {0} := by decide
  have hz (i) : (support (v i) \ {0}).card = 0 := by
    simpa [Layout.residualSites, pins] using hc i
  have cost : residualWeight {0} v = 0 := by simp [residualWeight, hz]
  rw [cost] at lower
  exact (by decide : ¬ forestCost 2 ≤ 0) lower

/-- Three interleaved blocks of two, four and two rows, pinned at sites 2, 0 and 3. -/
private def interleaved : Layout 4 3 where
  block := ![0, 1, 2, 1, 0, 1, 2, 1]
  pivot := ⟨![2, 0, 3], by decide⟩

private def threeBlocks : Family 4 :=
  ![word ![I,I,X,I], word ![X,I,Z,I], word ![Z,I,Z,X], word ![Y,X,Z,I],
    word ![I,I,Y,I], word ![Y,Y,Z,I], word ![Z,I,Z,Y], word ![Y,Z,Z,I]]

private def caps : Budget 4 := ![0, 0, 0, 1, 0, 1, 0, 1]

example : interleaved.Valid ∧ (∀ b, interleaved.kraft caps b = 2) := by
  constructor
  · unfold Layout.Valid
    decide
  · intro b
    fin_cases b <;>
      simp only [Layout.kraft, Layout.rows, Finset.sum_filter, Nat.reduceMul, Fin.sum_univ_succ] <;>
      norm_num [interleaved, caps]

example : interleaved.Meets threeBlocks caps ∧ interleaved.DisjointSpectators threeBlocks ∧
    OneConflict threeBlocks ∧ (∀ i, (interleaved.residualSites (threeBlocks i)).card = caps i) := by
  unfold Layout.Meets Layout.Pinned Layout.DisjointSpectators OneConflict
  decide

example : ¬ interleaved.ParetoMinimal (fun _ => 1) := by
  intro h
  have hm : interleaved.Meets threeBlocks (fun _ => 1) := by
    unfold Layout.Meets Layout.Pinned
    decide
  exact (by decide : (interleaved.residualSites (threeBlocks 0)).card ≠ 1) (h.2 threeBlocks hm 0)

private def twoBlocks : Layout 4 2 where
  block := ![0, 0, 0, 0, 1, 1, 1, 1]
  pivot := ⟨![0, 1], by decide⟩

private def pooled : Budget 4 := ![0, 0, 0, 2, 2, 2, 2, 2]

example : twoBlocks.kraft pooled 0 = 28 / 9 ∧ twoBlocks.kraft pooled 1 = 4 / 9 ∧
    (∑ b, twoBlocks.kraft pooled b) < 4 := by
  simp only [Layout.kraft, Layout.rows, Finset.sum_filter, Nat.reduceMul, Fin.sum_univ_succ]
  norm_num [twoBlocks, pooled]

/-- CNOT between the two spectators creates a valid competitor with three clashes on one pair. -/
private def shared : Family 4 :=
  ![word ![X,I,I,I], word ![Y,I,X,X], word ![Y,I,Y,X], word ![Y,I,Z,I],
    word ![Z,X,I,I], word ![Z,Y,I,X], word ![Z,Y,Z,Y], word ![Z,Y,Z,Z]]

example : twoBlocks.Meets shared (fun _ => 2) ∧ ¬ twoBlocks.DisjointSpectators shared ∧
    (conflicts (shared 1) (shared 6)).card = 3 := by
  unfold Layout.Meets Layout.Pinned Layout.DisjointSpectators
  decide

end DeepDiveExpansionFollowup2.Sanity
