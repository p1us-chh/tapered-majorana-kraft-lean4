module

public import DeepDiveExpansionFollowup2.Defs

@[expose] public section

namespace DeepDiveExpansionFollowup2

/-- Blockwise Kraft capacity characterizes all labelled residual weight budgets on exactly
`n` qubits. Each feasible budget admits a realization with block-disjoint spectators and one
local anticommutation per pair. The attainable Pareto frontier is equality in every block. -/
def DeepDiveExpansionFollowup2Target : Prop :=
  ∀ {n k : ℕ} (L : Layout n k), L.Valid → ∀ cap : Budget n,
    (L.Feasible cap ↔ ∀ b, L.kraft cap b ≤ 2) ∧
    (L.Feasible cap → ∃ v, L.Meets v cap ∧ L.DisjointSpectators v ∧ OneConflict v) ∧
    (L.ParetoMinimal cap ↔ ∀ b, L.kraft cap b = 2)

end DeepDiveExpansionFollowup2
