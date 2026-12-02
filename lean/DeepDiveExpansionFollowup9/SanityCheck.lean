module

import DeepDiveExpansionFollowup9.Defs
import Mathlib.Data.Fin.VecNotation

namespace DeepDiveExpansionFollowup9.Sanity

open TaperedMajoranaWeight DeepDiveExpansionFollowup2

private inductive Letter where
  | I | X | Y | Z
  deriving DecidableEq

open Letter

private def word {n} (s : Fin n → Letter) : Pauli n where
  x q := decide (s q = X ∨ s q = Y)
  z q := decide (s q = Z ∨ s q = Y)

private def single {n : ℕ} (p : Fin n) : Layout n 1 where
  block _ := 0
  pivot := ⟨fun _ => p, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem count_from_finset {n : ℕ} (G : InteractionGraph n) [DecidableRel G.Adj] :
    edgeCount G = G.edgeFinset.card := by
  rw [edgeCount, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

/-- With one mode the pair is exactly the pinned parity and has residual weight zero. -/
private def oneMode : Family 1 := ![word ![X], word ![Y]]

example : (single (0 : Fin 1)).Valid ∧ (single 0).Pinned oneMode ∧
    pairWeight (single 0) oneMode 0 1 = 0 := by
  unfold Layout.Valid Layout.Pinned
  decide

example : ¬ CanLocalize (single (0 : Fin 1)) ⊤ := by
  rintro ⟨v, hp, hg⟩
  have edge := hg (show (⊤ : InteractionGraph 1).Adj 0 1 from by decide)
  have rows : (single (0 : Fin 1)).rows 0 = {0, 1} := by decide
  have par := hp.2 0
  rw [rows] at par
  have hw := edge.2.2
  unfold pairWeight at hw
  rw [par] at hw
  exact (by decide : ¬ ((single (0 : Fin 1)).residualSites (zAt ((single 0).pivot 0))).card = 1) hw

/-- Two triangles and a disjoint edge on eight Majoranas. -/
private def eight : Family 4 :=
  ![word ![Z,X,X,I], word ![Z,X,Y,I], word ![Z,X,Z,I],
    word ![I,Y,I,X], word ![I,Y,I,Y], word ![I,Y,I,Z], word ![X,X,I,I], word ![Y,X,I,I]]

private def eightRequests : InteractionGraph 4 :=
  SimpleGraph.fromRel fun i j => i.val / 3 = j.val / 3

example : (single (1 : Fin 4)).Valid ∧ CanLocalize (single 1) eightRequests ∧
    edgeCount (oneSiteGraph (single 1) eight) = 7 := by
  refine ⟨?_, ⟨eight, ?_, ?_⟩, ?_⟩
  · unfold Layout.Valid
    decide
  · unfold Layout.Pinned
    decide
  · rw [SimpleGraph.le_iff_adj]
    unfold eightRequests
    decide
  · rw [count_from_finset]
    decide

/-- Three disjoint requests on six labels cover the block and trigger the matching obstruction. -/
private def matching : InteractionGraph 3 :=
  SimpleGraph.fromRel fun i j => i.val / 2 = j.val / 2

example : PreservesBlocks (single 0) matching ∧ ¬ BlockCriterion (single 0) matching 0 := by
  constructor
  · intro _ _ _
    rfl
  · have h : IsPerfectMatchingOn (single 0) matching 0 := by
      unfold IsPerfectMatchingOn matching ExistsUnique
      decide
    have hs : ((single (0 : Fin 3)).rows 0).card = 6 := by decide
    simp [BlockCriterion, hs, h]

/-- Six requested triangle edges attain the triangle-factor threshold. -/
private def hexon : Family 3 :=
  ![word ![X,X,I], word ![X,Y,I], word ![X,Z,I], word ![Y,I,X], word ![Y,I,Y], word ![Y,I,Z]]

private def twoTriangles : InteractionGraph 3 :=
  SimpleGraph.fromRel fun i j => i.val / 3 = j.val / 3

example : HasTriangleFactor twoTriangles ∧ (single 0).Pinned hexon ∧
    edgeCount (twoTriangles ⊓ oneSiteGraph (single 0) hexon) = 6 := by
  refine ⟨⟨{{0, 1, 2}, {3, 4, 5}}, ?_, ?_⟩, ?_, ?_⟩
  · unfold twoTriangles
    decide
  · let left : Finset (Fin (2 * 3)) := {0, 1, 2}
    let right : Finset (Fin (2 * 3)) := {3, 4, 5}
    let part (i : Fin (2 * 3)) := if i.val < 3 then left else right
    have cover : ∀ i, part i ∈ ({left, right} : Finset _) ∧ i ∈ part i := by decide
    have hl : ∀ i ∈ left, left = part i := by decide
    have hr : ∀ i ∈ right, right = part i := by decide
    intro i
    refine ⟨part i, cover i, ?_⟩
    rintro s ⟨hs, hi⟩
    change s ∈ ({left, right} : Finset _) at hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hl i hi
    · obtain rfl := Finset.mem_singleton.mp hs
      exact hr i hi
  · unfold Layout.Pinned
    decide
  · unfold twoTriangles
    rw [count_from_finset]
    decide

/-- Two interleaved four-label blocks realize twelve labelled pairs on two residual qubits. -/
private def spin : Layout 4 2 where
  block := ![1, 0, 1, 0, 1, 0, 1, 0]
  pivot := ⟨![0, 2], by decide⟩

private def twoTetrons : Family 4 :=
  ![word ![Z,I,X,X], word ![X,X,I,I], word ![Z,I,X,Y], word ![X,Y,I,I],
    word ![Z,I,X,Z], word ![X,Z,I,I], word ![Z,I,Y,I], word ![Y,I,I,I]]

example : spin.Valid ∧ spin.Pinned twoTetrons ∧
    edgeCount (oneSiteGraph spin twoTetrons) = 12 ∧ pairWeight spin twoTetrons 6 1 = 1 ∧
    ¬ (oneSiteGraph spin twoTetrons).Adj 6 1 := by
  rw [count_from_finset]
  unfold Layout.Valid Layout.Pinned
  decide

end DeepDiveExpansionFollowup9.Sanity
