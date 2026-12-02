module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace TaperedMajoranaWeight

/-- Phase-free Pauli word. The local pairs 00, 10, 11, 01 encode I, X, Y, Z. -/
@[ext] structure Pauli (n : ℕ) where
  x : Fin n → Bool
  z : Fin n → Bool

instance {n : ℕ} : DecidableEq (Pauli n) := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.z = b.z) (by cases a; cases b; simp)

/-- There are two labelled Majorana generators for each of the n modes. -/
abbrev Family (n : ℕ) := Fin (2 * n) → Pauli n

/-- Addition in F₂ of a finite collection of bits. -/
def xorSum {ι : Type*} (s : Finset ι) (f : ι → Bool) : Bool :=
  (s.filter (fun i => f i = true)).card % 2 == 1

/-- The binary symplectic form x · z' + z · x'. -/
def symplectic {n : ℕ} (v w : Pauli n) : Bool :=
  xorSum Finset.univ fun q => (v.x q && w.z q) != (v.z q && w.x q)

/-- The off-diagonal symplectic products of the entire family are one.
The resulting even-order Gram matrix is invertible over F₂. -/
def IsFrame {n : ℕ} (v : Family n) : Prop :=
  ∀ i j, i ≠ j → symplectic (v i) (v j) = true

instance {n : ℕ} (v : Family n) : Decidable (IsFrame v) := by
  unfold IsFrame
  infer_instance

/-- Product of the specified generators modulo scalar phase. -/
def parity {n : ℕ} (v : Family n) (s : Finset (Fin (2 * n))) : Pauli n where
  x q := xorSum s fun i => (v i).x q
  z q := xorSum s fun i => (v i).z q

def zAt {n : ℕ} (p : Fin n) : Pauli n where
  x _ := false
  z q := decide (q = p)

def support {n : ℕ} (v : Pauli n) : Finset (Fin n) :=
  Finset.univ.filter fun q => (v.x q || v.z q) = true

def weight {n : ℕ} (v : Pauli n) : ℕ := (support v).card

def totalWeight {n : ℕ} (v : Family n) : ℕ := ∑ i, weight (v i)

/-- Sum of support sizes outside the designated parity coordinates. -/
def residualWeight {n : ℕ} (pins : Finset (Fin n)) (v : Family n) : ℕ :=
  ∑ i, (support (v i) \ pins).card

/-- A single local change of Pauli axes normalizes any one-site parity to Z. -/
def OneParity {n : ℕ} (p : Fin n) (v : Family n) : Prop :=
  IsFrame v ∧ parity v Finset.univ = zAt p

instance {n : ℕ} (p : Fin n) (v : Family n) : Decidable (OneParity p v) := by
  unfold OneParity
  infer_instance

/-- The first 2u generator labels belong to the up-spin modes. -/
def upBlock (u d : ℕ) : Finset (Fin (2 * (u + d))) :=
  Finset.univ.filter fun i => i.val < 2 * u

/-- Independent spin parities on distinct coordinates, in local Z axes. -/
def SpinParities (u d : ℕ) (p q : Fin (u + d)) (v : Family (u + d)) : Prop :=
  IsFrame v ∧ p ≠ q ∧ parity v (upBlock u d) = zAt p ∧
    parity v (Finset.univ \ upBlock u d) = zAt q

instance (u d : ℕ) (p q : Fin (u + d)) (v : Family (u + d)) :
    Decidable (SpinParities u d p q v) := by
  unfold SpinParities
  infer_instance

/-- External path length of a breadth-first two-root ternary forest with 2m
leaves. The formula is used at positive m. -/
def forestCost (m : ℕ) : ℕ :=
  let h := Nat.log 3 m
  2 * m * h + 3 * (m - 3 ^ h)

/-- Exact optimization requires both a feasible witness and a universal bound. -/
def HasMinimum {α : Type*} (feasible : α → Prop) (cost : α → ℕ) (b : ℕ) : Prop :=
  (∃ a, feasible a ∧ cost a = b) ∧ ∀ a, feasible a → b ≤ cost a

end TaperedMajoranaWeight
