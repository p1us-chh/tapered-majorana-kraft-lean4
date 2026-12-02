module

import TaperedMajoranaWeight.Defs
import Mathlib.Data.Fin.VecNotation

namespace TaperedMajoranaWeight.Sanity

private inductive Letter where
  | I | X | Y | Z
  deriving DecidableEq

open Letter

private def word {n : ℕ} (letters : Fin n → Letter) : Pauli n where
  x q := decide (letters q = X ∨ letters q = Y)
  z q := decide (letters q = Z ∨ letters q = Y)

private def oneMode : Family 1 := ![word ![X], word ![Y]]

example : OneParity 0 oneMode ∧ totalWeight oneMode = 2 ∧
    residualWeight {0} oneMode = 0 := by decide

/-- The cheaper two-mode frame has weight-two total parity. -/
private def freeTwo : Family 2 :=
  ![word ![Y,I], word ![Z,I], word ![X,X], word ![X,Y]]

private def pinnedTwo : Family 2 :=
  ![word ![Y,I], word ![X,X], word ![X,Y], word ![X,Z]]

example : IsFrame freeTwo ∧ totalWeight freeTwo = 6 ∧
    weight (parity freeTwo Finset.univ) = 2 := by decide

example : OneParity 0 pinnedTwo ∧ totalWeight pinnedTwo = 7 ∧
    residualWeight {0} pinnedTwo = 3 := by decide

/-- X and Y at the pivot select two triples on disjoint remaining qubits. -/
private def pinnedThree : Family 3 :=
  ![word ![X,X,I], word ![X,Y,I], word ![X,Z,I],
    word ![Y,I,X], word ![Y,I,Y], word ![Y,I,Z]]

example : OneParity 0 pinnedThree ∧ totalWeight pinnedThree = 12 ∧
    residualWeight {0} pinnedThree = 6 := by decide

example : IsFrame (Function.update pinnedThree 0 (zAt 0)) ∧
    totalWeight (Function.update pinnedThree 0 (zAt 0)) = 11 := by decide

private def spinOneOne : Family 2 :=
  ![word ![X,Z], word ![Y,Z], word ![I,X], word ![I,Y]]

example : SpinParities 1 1 0 1 spinOneOne ∧ totalWeight spinOneOne = 6 ∧
    residualWeight {0, 1} spinOneOne = 0 := by decide

private def spinOneTwo : Family 3 :=
  ![word ![X,Z,I], word ![Y,Z,I], word ![I,Y,I],
    word ![I,X,X], word ![I,X,Y], word ![I,X,Z]]

example : SpinParities 1 2 0 1 spinOneTwo ∧ totalWeight spinOneTwo = 11 ∧
    residualWeight {0, 1} spinOneTwo = 3 ∧
    weight (parity spinOneTwo Finset.univ) = 2 := by decide

example : ¬ SpinParities 1 2 1 0 spinOneTwo := by decide

private def spinTwoTwo : Family 4 :=
  ![word ![Y,Z,I,I], word ![X,Z,X,I], word ![X,Z,Y,I], word ![X,Z,Z,I],
    word ![I,Y,I,I], word ![I,X,I,X], word ![I,X,I,Y], word ![I,X,I,Z]]

example : SpinParities 2 2 0 1 spinTwoTwo ∧ totalWeight spinTwoTwo = 18 ∧
    residualWeight {0, 1} spinTwoTwo = forestCost 2 + forestCost 2 := by decide

example : forestCost 1 = 0 ∧ forestCost 3 = 6 ∧ forestCost 4 = 11 ∧
    forestCost 9 = 36 := by decide

end TaperedMajoranaWeight.Sanity
