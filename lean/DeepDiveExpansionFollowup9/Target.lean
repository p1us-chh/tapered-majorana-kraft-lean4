module

public import DeepDiveExpansionFollowup9.Defs

@[expose] public section

namespace DeepDiveExpansionFollowup9

open TaperedMajoranaWeight DeepDiveExpansionFollowup2

/-- Classify simultaneous one-qubit bilinears under independently fixed parities.
The complete-graph optimum adds across blocks. When every block size is divisible
by six, reaching one localized requested edge per Majorana is equivalent to a
spanning triangle factor of the parity-preserving request graph. -/
def DeepDiveExpansionFollowup9Target : Prop :=
  ∀ {n k : ℕ} (L : Layout n k), L.Valid →
    (∀ G : InteractionGraph n,
      CanLocalize L G ↔ PreservesBlocks L G ∧ ∀ b, BlockCriterion L G b) ∧
    IsGreatest {c : ℕ | ∃ v : Family n, L.Pinned v ∧ edgeCount (oneSiteGraph L v) = c}
      (∑ b, blockMaximum (L.rows b).card) ∧
    ((∀ b, 6 ∣ (L.rows b).card) → ∀ G : InteractionGraph n, PreservesBlocks L G →
      ((∃ v : Family n, L.Pinned v ∧ 2 * n ≤ edgeCount (G ⊓ oneSiteGraph L v)) ↔
        HasTriangleFactor G))

end DeepDiveExpansionFollowup9
