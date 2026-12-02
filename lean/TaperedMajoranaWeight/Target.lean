module

public import TaperedMajoranaWeight.Defs

@[expose] public section

namespace TaperedMajoranaWeight

/-- With one parity qubit, every generator pays one letter at the pivot and
the two-root forest attains the minimum residual cost. For two or more modes
one can strictly decrease the full cost by exchanging a generator for parity.
With two spin parities the sharp residual costs add for every positive split. -/
def TaperedMajoranaWeightTarget : Prop :=
  (∀ (n : ℕ) (p : Fin n),
    HasMinimum (OneParity p) (residualWeight {p}) (forestCost n) ∧
    ∀ v, OneParity p v →
      totalWeight v = 2 * n + residualWeight {p} v ∧
      (2 ≤ n → ∃ i, IsFrame (Function.update v i (zAt p)) ∧
        totalWeight (Function.update v i (zAt p)) < totalWeight v)) ∧
  (∀ (u d : ℕ), 0 < u → 0 < d → ∀ (p q : Fin (u + d)), p ≠ q →
    HasMinimum (SpinParities u d p q) (residualWeight {p, q}) (forestCost u + forestCost d))

end TaperedMajoranaWeight
