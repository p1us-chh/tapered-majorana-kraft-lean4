module

public import TaperedMajoranaWeight.Target
import Mathlib.Tactic

@[expose] public section

namespace TaperedMajoranaWeight

open Finset
open scoped BigOperators

private abbrev Bit := ZMod 2
private abbrev Letter := Bit × Bit
private abbrev Word (C : Type*) := C → Letter

private def bit (b : Bool) : Bit := if b then 1 else 0

private def letters {n : ℕ} (v : Pauli n) : Word (Fin n) :=
  fun q => (bit (v.x q), bit (v.z q))

private def toPauli {n : ℕ} (w : Word (Fin n)) : Pauli n where
  x q := decide ((w q).1 = 1)
  z q := decide ((w q).2 = 1)

@[simp] private lemma letters_toPauli {n} (w : Word (Fin n)) :
    letters (toPauli w) = w := by
  have h : ∀ a : Bit, bit (decide (a = 1)) = a := by decide
  funext q
  exact Prod.ext (h _) (h _)

private lemma letters_injective {n} : Function.Injective (@letters n) := by
  intro v w h
  have hb : Function.Injective bit := by decide
  ext q
  · exact hb (congrArg (fun f : Word (Fin n) => (f q).1) h)
  · exact hb (congrArg (fun f : Word (Fin n) => (f q).2) h)

private lemma bit_xorSum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    bit (xorSum s f) = ∑ i ∈ s, bit (f i) := by
  simp only [bit, Finset.sum_boole]
  unfold xorSum
  generalize (s.filter (fun i => f i = true)).card = k
  have hk := Nat.mod_lt k (by decide : 0 < 2)
  apply ZMod.val_injective
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;>
    simp [h, ZMod.val_natCast, ZMod.val_one]

private def localPair (a b : Letter) : Bit := a.1 * b.2 + a.2 * b.1

private def pairing {C : Type*} [Fintype C] (a b : Word C) : Bit :=
  ∑ q, localPair (a q) (b q)

@[simp] private lemma localPair_self (a : Letter) : localPair a a = 0 := by
  exact (by decide : ∀ x : Letter, localPair x x = 0) a

@[simp] private lemma localPair_zero (a : Letter) : localPair a 0 = 0 := by
  simp [localPair]

@[simp] private lemma zero_localPair (a : Letter) : localPair 0 a = 0 := by
  simp [localPair]

@[simp] private lemma pairing_self {C} [Fintype C] (a : Word C) : pairing a a = 0 := by
  simp [pairing]

private lemma pairing_comm {C} [Fintype C] (a b : Word C) : pairing a b = pairing b a := by
  simp only [pairing, localPair]
  congr 1
  funext q
  ring

private lemma pairing_sum {C ι : Type*} [Fintype C] (a : Word C) (s : Finset ι)
    (v : ι → Word C) : pairing a (∑ i ∈ s, v i) = ∑ i ∈ s, pairing a (v i) := by
  classical
  simp only [pairing, localPair, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_comm

private lemma pairing_letters {n} (a b : Pauli n) :
    pairing (letters a) (letters b) = bit (symplectic a b) := by
  rw [symplectic, bit_xorSum, pairing]
  apply Finset.sum_congr rfl
  intro q _
  exact (by decide : ∀ x z y t : Bool,
    localPair (bit x, bit z) (bit y, bit t) = bit ((x && t) != (z && y))) _ _ _ _

private lemma letters_parity {n} (v : Family n) (s : Finset (Fin (2*n))) :
    letters (parity v s) = ∑ i ∈ s, letters (v i) := by
  funext q
  apply Prod.ext <;> simp [letters, parity, bit_xorSum, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]

private def Z : Letter := (0, 1)

private def pin {C : Type*} [DecidableEq C] (p : C) : Word C :=
  fun q => if q = p then Z else 0

@[simp] private lemma letters_zAt {n} (p : Fin n) : letters (zAt p) = pin p := by
  funext q
  by_cases h : q = p <;> simp [letters, zAt, pin, Z, bit, h]

@[simp] private lemma pairing_pin {C} [Fintype C] [DecidableEq C] (a : Word C) (p : C) :
    pairing a (pin p) = (a p).1 := by
  classical
  unfold pairing pin
  simp only [apply_ite (localPair _), localPair_zero]
  simp [localPair, Z]

private def Frame {C ι : Type*} [Fintype C] (v : ι → Word C) : Prop :=
  ∀ i j, i ≠ j → pairing (v i) (v j) = 1

private lemma frame_iff {n} (v : Family n) : IsFrame v ↔ Frame (fun i => letters (v i)) := by
  have h : ∀ b : Bool, bit b = 1 ↔ b = true := by decide
  simp only [IsFrame, Frame, pairing_letters, h]

private def site (a : Letter) : ℕ := if a ≠ 0 then 1 else 0

private def lengthOn {C : Type*} (t : Finset C) (w : Word C) : ℕ :=
  ∑ q ∈ t, site (w q)

private lemma lengthOn_eq {n} (pins : Finset (Fin n)) (v : Pauli n) :
    lengthOn (univ \ pins) (letters v) = (support v \ pins).card := by
  classical
  have h : ∀ x z : Bool, (bit x, bit z) ≠ (0 : Letter) ↔ (x || z) = true := by decide
  simp only [lengthOn, site, letters, h, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext q
  simp [support, and_comm]

private lemma residual_eq {n} (pins : Finset (Fin n)) (v : Family n) :
    residualWeight pins v = ∑ i, lengthOn (univ \ pins) (letters (v i)) := by
  simp [residualWeight, lengthOn_eq]

private lemma frame_pair_sum {n} (v : Family n) (hv : IsFrame v) (s : Finset (Fin (2*n)))
    (he : Even s.card) (i : Fin (2*n)) :
    pairing (letters (v i)) (letters (parity v s)) = if i ∈ s then 1 else 0 := by
  classical
  rw [letters_parity, pairing_sum]
  have hf := (frame_iff v).mp hv
  calc
    _ = ∑ j ∈ s, (if j ≠ i then (1 : Bit) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; simp
      · simp [h, hf i j (Ne.symm h)]
    _ = _ := by
      rw [Finset.sum_boole]
      by_cases hi : i ∈ s
      · have heq : s.filter (fun j => j ≠ i) = s.erase i := by ext; simp [and_comm]
        rw [ite_eq_left hi, heq, Finset.card_erase_of_mem hi]
        apply ZMod.natCast_eq_one_iff_odd.mpr
        obtain ⟨k,hk⟩ := he
        have := Finset.card_pos.mpr ⟨i, hi⟩
        exact ⟨k-1, by omega⟩
      · have h : s.filter (fun j => j ≠ i) = s := Finset.filter_true_of_mem (by grind)
        simpa [hi, h] using he.natCast_zmod_two

private lemma block_x {n} {v : Family n} (hf : IsFrame v) {s : Finset (Fin (2*n))}
    (he : Even s.card) {p : Fin n} (hp : parity v s = zAt p) (i : Fin (2*n)) :
    (letters (v i) p).1 = if i ∈ s then 1 else 0 := by
  simpa [hp] using frame_pair_sum v hf s he i

private def axis : Fin 3 → Letter := ![(1, 0), (1, 1), (0, 1)]

private def accepts (a : Letter) (k : Fin 3) : Prop := a = 0 ∨ a = axis k

private instance (a : Letter) (k : Fin 3) : Decidable (accepts a k) := by
  unfold accepts
  infer_instance

private lemma axes_commute (a b : Letter) (k : Fin 3) :
    accepts a k → accepts b k → localPair a b = 0 := by
  exact (by decide : ∀ a b k, accepts a k → accepts b k → localPair a b = 0) a b k

/-- The fraction of measurement settings agreeing with a word on the retained sites. -/
private lemma setting_mass {C : Type*} [DecidableEq C] (t : Finset C) (w : Word C) :
    (1/3 : ℚ) ^ lengthOn t w =
      ∑ f : t → Fin 3, if ∀ q : t, accepts (w q) (f q) then (1/3 : ℚ)^t.card else 0 := by
  classical
  have count : ∀ a : Letter, (univ.filter (accepts a)).card = if a = 0 then 3 else 1 := by
    decide
  have ha (a : Letter) : (1/3 : ℚ)^site a =
      ∑ k : Fin 3, if accepts a k then (1/3 : ℚ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, count]
    by_cases h : a = 0 <;> norm_num [site, h]
  rw [lengthOn, ← Finset.sum_attach t (fun q => site (w q))]
  change (1/3 : ℚ) ^ (∑ q : t, site (w q)) = _
  rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [ha]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : ∀ q : t, accepts (w q) (f q)
  · simp [h]
  · obtain ⟨q,hq⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

/-- Two rows with the same tag must clash on a retained site. Counting common
measurement settings therefore gives a Kraft bound of two for this block. -/
private lemma kraft {C ι : Type*} [Fintype C] [DecidableEq C] (s : Finset ι) (t : Finset C)
    (w : ι → Word C) (frame : Frame w) (tag : ι → Bit)
    (off : ∀ i ∈ s, ∀ j ∈ s, tag i = tag j → ∀ q ∉ t, localPair (w i q) (w j q) = 0) :
    ∑ i ∈ s, (1/3 : ℚ)^lengthOn t (w i) ≤ 2 := by
  classical
  simp_rw [setting_mass]
  rw [Finset.sum_comm]
  let mass : ℚ := (1/3 : ℚ)^t.card
  have bound (f : t → Fin 3) :
      ∑ i ∈ s, (if ∀ q : t, accepts (w i q) (f q) then mass else 0) ≤ 2 * mass := by
    let compatible := s.filter (fun i => ∀ q : t, accepts (w i q) (f q))
    have hc : compatible.card ≤ 2 := by
      have h := Finset.card_le_card_of_injOn (s := compatible) (t := univ) tag
        (fun _ _ => mem_univ _) (by
          intro i hi j hj ht
          obtain ⟨his, hai⟩ := Finset.mem_filter.mp hi
          obtain ⟨hjs, haj⟩ := Finset.mem_filter.mp hj
          by_contra hne
          have hz : pairing (w i) (w j) = 0 := by
            apply Finset.sum_eq_zero
            intro q _
            by_cases hq : q ∈ t
            · exact axes_commute _ _ (f ⟨q,hq⟩) (hai ⟨q,hq⟩) (haj ⟨q,hq⟩)
            · exact off i his j hjs ht q hq
          have := frame i j hne
          exact one_ne_zero (this.symm.trans hz))
      simpa using h
    rw [← Finset.sum_filter]
    change ∑ _i ∈ compatible, mass ≤ _
    simpa using mul_le_mul_of_nonneg_right (show (compatible.card : ℚ) ≤ 2 by exact_mod_cast hc)
      (show 0 ≤ mass by dsimp [mass]; positivity)
  calc
    _ ≤ ∑ _f : t → Fin 3, 2 * mass := Finset.sum_le_sum (fun f _ => bound f)
    _ = 2 := by
      simp [mass, nsmul_eq_mul]
      rw [mul_left_comm]
      simp

private lemma cancel_thirds (h : ℕ) : (3 : ℚ)^h * (1/3 : ℚ)^h = 1 := by
  rw [← mul_pow]
  norm_num

/-- The affine minorant through the two consecutive integral depths h and h+1. -/
private lemma depth_inequality (h l : ℕ) :
    3 + 2 * (h : ℚ) ≤ 2 * (l : ℚ) + 3 * (3 : ℚ)^h * (1/3 : ℚ)^l := by
  rcases le_total l h with hl | hl
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    have hk : 3 + 2 * (k : ℚ) ≤ 3 * (3 : ℚ)^k := by
      clear hl
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        nlinarith [show (1 : ℚ) ≤ 3^k by exact one_le_pow₀ (by norm_num)]
    rw [Nat.cast_add, pow_add]
    nlinarith [cancel_thirds l, show (3 : ℚ)^l * 3^k * (1/3 : ℚ)^l = 3^k by
      linear_combination (3 : ℚ)^k * cancel_thirds l]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    rcases k with _ | _ | k
    · simp only [Nat.add_zero]; linarith [cancel_thirds h]
    · rw [Nat.cast_add, pow_add]
      norm_num
      linarith [cancel_thirds h]
    · push_cast
      have hp : 0 ≤ (3 : ℚ) * 3^h * (1/3 : ℚ)^(h + (k+2)) := by positivity
      linarith

private lemma length_bound {ι : Type*} (s : Finset ι) (m : ℕ) (hm : 0 < m)
    (hc : s.card = 2*m) (l : ι → ℕ) (hk : ∑ i ∈ s, (1/3 : ℚ)^(l i) ≤ 2) :
    forestCost m ≤ ∑ i ∈ s, l i := by
  let h := Nat.log 3 m
  have hp : 3 ^ h ≤ m := Nat.pow_log_le_self 3 hm.ne'
  have hs := Finset.sum_le_sum (s := s) (fun i _ => depth_inequality h (l i))
  simp only [Finset.sum_const, nsmul_eq_mul, hc, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hk' := mul_le_mul_of_nonneg_left hk (show 0 ≤ 3 * (3 : ℚ)^h by positivity)
  unfold forestCost
  change 2 * m * h + 3 * (m - 3^h) ≤ _
  have hc' : ((2*m : ℕ) : ℚ) = 2*(m : ℚ) := by push_cast; rfl
  rw [hc'] at hs
  have hn : (2 : ℚ)*m*h + 3*((m : ℚ)-3^h) ≤ ∑ i ∈ s, (l i : ℚ) := by linarith
  exact_mod_cast (by simpa [Nat.cast_sub hp] using hn :
    ((2*m*h + 3*(m-3^h) : ℕ) : ℚ) ≤ ((∑ i ∈ s, l i : ℕ) : ℚ))


private lemma pinned_bound {C ι : Type*} [Fintype C] [DecidableEq C]
    (w : ι → Word C) (hf : Frame w) (s : Finset ι) (m : ℕ) (hm : 0 < m)
    (hc : s.card = 2*m) (pins : Finset C) (p : C)
    (hx : ∀ i ∈ s, ∀ q ∈ pins, (w i q).1 = if q = p then 1 else 0) :
    forestCost m ≤ ∑ i ∈ s, lengthOn (univ \ pins) (w i) := by
  apply length_bound s m hm hc
  apply kraft s _ w hf (fun i => (w i p).2)
  intro i hi j hj htag q hq
  have hmem : q ∈ pins := by simpa using hq
  by_cases he : q = p
  · subst q
    have h : w i p = w j p := Prod.ext ((hx i hi p hmem).trans (hx j hj p hmem).symm) htag
    simp [h]
  · simp [localPair, hx i hi q hmem, hx j hj q hmem, he]

private lemma one_x {n} {p : Fin n} {v : Family n} (hv : OneParity p v) (i : Fin (2*n)) :
    (letters (v i) p).1 = 1 := by
  simpa using block_x hv.1 (s := univ) (by simp) hv.2 i

private lemma one_lower {n} (p : Fin n) {v : Family n} (hv : OneParity p v) :
    forestCost n ≤ residualWeight {p} v := by
  rw [residual_eq]
  apply pinned_bound _ ((frame_iff _).mp hv.1) _ n (by have := p.isLt; omega) (by simp) _ p
  intro i _ q hq
  obtain rfl := mem_singleton.mp hq
  simp [one_x hv]

private def labels (u d : ℕ) : Fin (2*u) ⊕ Fin (2*d) ≃ Fin (2*(u+d)) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp] private lemma inl_up (u d : ℕ) (i : Fin (2*u)) :
    labels u d (.inl i) ∈ upBlock u d := by
  simp [upBlock, labels]

@[simp] private lemma inr_down (u d : ℕ) (j : Fin (2*d)) :
    labels u d (.inr j) ∉ upBlock u d := by
  simp [upBlock, labels]

private lemma sum_up {M : Type*} [AddCommMonoid M] (u d : ℕ) (f : Fin (2*(u+d)) → M) :
    ∑ i ∈ upBlock u d, f i = ∑ i, f (labels u d (.inl i)) := by
  rw [← Fintype.sum_ite_mem, ← (labels u d).sum_comp, Fintype.sum_sum_type]
  simp

private lemma sum_down {M : Type*} [AddCommMonoid M] (u d : ℕ) (f : Fin (2*(u+d)) → M) :
    ∑ i ∈ univ \ upBlock u d, f i = ∑ i, f (labels u d (.inr i)) := by
  rw [← Fintype.sum_ite_mem, ← (labels u d).sum_comp, Fintype.sum_sum_type]
  simp

private lemma card_up (u d : ℕ) : (upBlock u d).card = 2*u := by
  simpa using sum_up u d (fun _ => (1 : ℕ))

private lemma card_down (u d : ℕ) : (univ \ upBlock u d).card = 2*d := by
  simpa using sum_down u d (fun _ => (1 : ℕ))

private lemma spin_lower {u d} (hu : 0 < u) (hd : 0 < d) {p q : Fin (u+d)} {v : Family (u+d)}
    (hv : SpinParities u d p q v) :
    forestCost u + forestCost d ≤ residualWeight {p,q} v := by
  classical
  obtain ⟨hf, hpq, hup, hdown⟩ := hv
  have xp := block_x hf (s := upBlock u d) (by simp [card_up]) hup
  have xq := block_x hf (s := univ \ upBlock u d) (by simp [card_down]) hdown
  rw [residual_eq, ← Finset.sum_sdiff (Finset.subset_univ (upBlock u d))]
  conv_rhs => rw [add_comm]
  apply Nat.add_le_add
  · apply pinned_bound _ ((frame_iff _).mp hf) _ u hu (card_up u d) _ p
    intro i hi c hc
    rcases (by simpa using hc : c = p ∨ c = q) with rfl | rfl
    · simp [xp, hi]
    · simp [xq, hi, hpq.symm]
  · apply pinned_bound _ ((frame_iff _).mp hf) _ d hd (card_down u d) _ q
    intro i hi c hc
    have hi' := (Finset.mem_sdiff.mp hi).2
    rcases (by simpa using hc : c = p ∨ c = q) with rfl | rfl
    · simp [xp, hi', hpq]
    · simp [xq, hi]

private lemma one_weight {n} {v : Family n} {p : Fin n} (hv : OneParity p v) (i : Fin (2*n)) :
    weight (v i) = 1 + (support (v i) \ {p}).card := by
  have hx := one_x hv i
  have hi : p ∈ support (v i) := by
    cases he : (v i).x p <;> simp_all [letters, bit, support]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hi)
  simp [weight] at *
  omega

private lemma cost_positive {n : ℕ} (hn : 2 ≤ n) : 0 < forestCost n := by
  unfold forestCost
  by_cases h : Nat.log 3 n = 0
  · simp [h]; omega
  · exact Nat.add_pos_left (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero h)) _

private lemma one_exchange {n} {p : Fin n} {v : Family n} (hv : OneParity p v) :
    totalWeight v = 2*n + residualWeight {p} v ∧
    (2 ≤ n → ∃ i, IsFrame (Function.update v i (zAt p)) ∧
      totalWeight (Function.update v i (zAt p)) < totalWeight v) := by
  classical
  constructor
  · simp [totalWeight, one_weight hv, Finset.sum_add_distrib, residualWeight]
  · intro hn
    have pos := lt_of_lt_of_le (cost_positive hn) (one_lower p hv)
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
    refine ⟨i, (frame_iff _).mpr ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = i
      · subst a
        simp [Function.update_of_ne (Ne.symm hab), pairing_comm (pin p), one_x hv]
      · by_cases hb : b = i
        · subst b; simp [Function.update_of_ne ha, one_x hv]
        · simpa [Function.update_of_ne ha, Function.update_of_ne hb] using (frame_iff _).mp hv.1 a b hab
    · have hz : weight (zAt p) = 1 := by
        have h : support (zAt p) = {p} := by ext; simp [support, zAt]
        simp [weight, h]
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j; simp [hz, one_weight hv]
        · simp [Function.update_of_ne hj]
      · exact ⟨i, mem_univ _, by simpa [hz, one_weight hv] using hi⟩


private lemma forest_average {m : ℕ} (hm : 0 < m) :
    forestCost m < 2*m*(Nat.log 3 m + 1) := by
  let h := Nat.log 3 m
  have ha : 3^h ≤ m := Nat.pow_log_le_self 3 hm.ne'
  have hb : m < 3^h * 3 := by simpa [h, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  change 2*m*h + 3*(m-3^h) < 2*m*(h+1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

private lemma forest_step {m : ℕ} (hm : 0 < m) :
    forestCost (m+1) = forestCost m + 2 * Nat.log 3 m + 3 := by
  let h := Nat.log 3 m
  have ha : 3^h ≤ m := Nat.pow_log_le_self 3 hm.ne'
  have hb : m < 3^(h+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  change forestCost (m+1) = 2*m*h + 3*(m-3^h) + 2*h + 3
  dsimp only [forestCost]
  by_cases he : m+1 = 3^(h+1)
  · have hl : Nat.log 3 (m+1) = h+1 := he ▸ Nat.log_pow (by decide) _
    rw [hl, ← he, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]
    rw [pow_succ] at he
    rw [Nat.mul_add 2 m 1, Nat.add_mul]
    omega
  · have hl : Nat.log 3 (m+1) = h := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    rw [hl, Nat.mul_add 2 m 1, Nat.add_mul]
    omega

private lemma short_row {ι : Type*} [Fintype ι] (m : ℕ) (hm : 0 < m)
    (hc : Fintype.card ι = 2*m) (l : ι → ℕ) (hs : ∑ i, l i ≤ forestCost m) :
    ∃ i, l i ≤ Nat.log 3 m := by
  by_contra! hall
  have h := Finset.sum_le_sum (s := (univ : Finset ι))
    (fun i _ => Nat.succ_le_of_lt (hall i))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] at h
  exact (forest_average hm).not_ge (h.trans hs)

private abbrev Rest {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :=
  ↥((univ : Finset ι).erase i)

/-- One ternary expansion, indexed by the untouched rows and the three children. -/
private def children {C ι : Type*} [DecidableEq C] [Fintype ι] [DecidableEq ι]
    (w : ι → Word C) (i : ι) (q : C) : Rest i ⊕ Fin 3 → Word C :=
  Sum.elim (fun j => w j.val) (fun k => Function.update (w i) q (axis k))

private lemma pairing_fresh {C} [Fintype C] [DecidableEq C] (a b : Word C)
    (q : C) (z : Letter) (hq : a q = 0) :
    pairing a (Function.update b q z) = pairing a b := by
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c = q
  · subst c; simp [hq]
  · simp [Function.update_of_ne h]

private lemma pairing_siblings {C} [Fintype C] [DecidableEq C] (w : Word C) (q : C)
    (a b : Letter) :
    pairing (Function.update w q a) (Function.update w q b) = localPair a b := by
  unfold pairing
  rw [Finset.sum_eq_single q]
  · simp
  · intro c _ h; simp [Function.update_of_ne h]
  · simp

private lemma frame_children {C ι} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
    {w : ι → Word C} (hf : Frame w) (i : ι) (q : C) (hz : ∀ j, w j q = 0) :
    Frame (children w i q) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hf a.val b.val (fun he => hab (congrArg Sum.inl (Subtype.ext he)))
    | inr b =>
      change pairing (w a.val) (Function.update (w i) q (axis b)) = 1
      rw [pairing_fresh _ _ _ _ (hz _)]
      exact hf _ _ (Finset.mem_erase.mp a.property).1
  | inr a =>
    cases b with
    | inl b =>
      change pairing (Function.update (w i) q (axis a)) (w b.val) = 1
      rw [pairing_comm, pairing_fresh _ _ _ _ (hz _)]
      exact hf _ _ (Finset.mem_erase.mp b.property).1
    | inr b =>
      change pairing (Function.update (w i) q (axis a)) (Function.update (w i) q (axis b)) = 1
      rw [pairing_siblings]
      exact (by decide : ∀ k l : Fin 3, k ≠ l → localPair (axis k) (axis l) = 1)
        a b (fun he => hab (congrArg Sum.inr he))

private lemma rest_sum {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (i : ι) (f : ι → M) : (∑ j : Rest i, f j.val) + f i = ∑ j, f j := by
  rw [Finset.sum_coe_sort]
  exact Finset.sum_erase_add _ _ (mem_univ i)

private lemma sum_children {C ι} [DecidableEq C] [Fintype ι] [DecidableEq ι]
    (w : ι → Word C) (i : ι) (q : C) (hz : w i q = 0) :
    ∑ j, children w i q j = ∑ j, w j := by
  rw [Fintype.sum_sum_type]
  change (∑ j : Rest i, w j.val) + (∑ k : Fin 3, Function.update (w i) q (axis k)) = _
  rw [← rest_sum i w]
  congr 1
  funext c
  rw [Finset.sum_apply, Fin.sum_univ_three]
  by_cases he : c = q
  · subst c; simp only [Function.update_self, hz]; decide
  · simp only [Function.update_of_ne he]
    exact (by decide : ∀ l : Letter, l+l+l = l) _

private lemma length_child {C} [DecidableEq C] (t : Finset C) (w : Word C)
    (q : C) (hq : q ∈ t) (hz : w q = 0) (k : Fin 3) :
    lengthOn t (Function.update w q (axis k)) = lengthOn t w + 1 := by
  have hsite : site (axis k) = 1 := (by decide : ∀ j, site (axis j) = 1) k
  unfold lengthOn
  rw [← Finset.sum_erase_add t _ hq, ← Finset.sum_erase_add t (fun c => site (w c)) hq]
  simp only [Function.update_self, hsite, hz, show site 0 = 0 by decide,
    Nat.add_zero, Nat.add_left_inj]
  apply Finset.sum_congr rfl
  intro c hc
  simp [Function.update_of_ne (Finset.mem_erase.mp hc).1]

private lemma cost_children {C ι} [DecidableEq C] [Fintype ι] [DecidableEq ι]
    (t : Finset C) (w : ι → Word C) (i : ι) (q : C) (hq : q ∈ t) (hz : w i q = 0) :
    ∑ j, lengthOn t (children w i q j) =
      (∑ j, lengthOn t (w j)) + 2 * lengthOn t (w i) + 3 := by
  rw [Fintype.sum_sum_type]
  change (∑ j : Rest i, lengthOn t (w j.val)) +
    (∑ k : Fin 3, lengthOn t (Function.update (w i) q (axis k))) = _
  simp only [length_child _ _ _ hq hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have := rest_sum i (fun j => lengthOn t (w j))
  omega


/-- The sites in s have been used for branching. All other nonpivot letters
still equal the base word, which can carry the other spin's fixed Z tag. -/
private structure Block {C : Type*} [Fintype C] [DecidableEq C] (m : ℕ)
    (s t : Finset C) (p : C) (base : Word C) (w : Fin (2*m) → Word C) : Prop where
  frame : Frame w
  parity_sum : ∑ i, w i = pin p
  cost : ∑ i, lengthOn t (w i) ≤ forestCost m
  pivot : ∀ i, (w i p).1 = 1
  outside : ∀ i c, c ∉ s → c ≠ p → w i c = base c

private def rootLetter : Fin 2 → Letter := ![(1,0), (1,1)]

private lemma block_roots {C} [Fintype C] [DecidableEq C] (p : C) (base : Word C)
    (t : Finset C) (hp : p ∉ t) (hb : ∀ c ∈ t, base c = 0) :
    Block 1 ∅ t p base (fun i => Function.update base p (rootLetter i)) := by
  constructor
  · intro i j hij
    rw [pairing_siblings]
    exact (by decide : ∀ i j, i ≠ j → localPair (rootLetter i) (rootLetter j) = 1) i j hij
  · change (∑ i : Fin 2, Function.update base p (rootLetter i)) = pin p
    funext c
    rw [Finset.sum_apply, Fin.sum_univ_two]
    by_cases he : c = p
    · subst c; simp only [Function.update_self, pin, ite_true]; decide
    · simp only [Function.update_of_ne he, pin, ite_eq_right he]
      exact (by decide : ∀ a : Letter, a+a = 0) _
  · have hl (i : Fin 2) : lengthOn t (Function.update base p (rootLetter i)) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hcp : c ≠ p := fun he => hp (he ▸ hc)
      simp [Function.update_of_ne hcp, hb c hc, site]
    change (∑ i : Fin 2, lengthOn t (Function.update base p (rootLetter i))) ≤ _
    simp [hl]
  · intro i
    rw [Function.update_self]
    exact (by decide : ∀ j, (rootLetter j).1 = 1) i
  · intro i c _ hc; exact Function.update_of_ne hc _ _

private lemma build_block {C} [Fintype C] [DecidableEq C] (p : C) (base : Word C)
    (t : Finset C) (hp : p ∉ t) (hb : ∀ c ∈ t, base c = 0) (s : Finset C)
    (hs : s ⊆ t) (m : ℕ) (hm : s.card + 1 = m) :
    ∃ w, Block m s t p base w := by
  classical
  subst m
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.card_empty, Nat.zero_add] using
      (show ∃ w, Block 1 ∅ t p base w from ⟨_, block_roots p base t hp hb⟩)
  | @insert q s hqs ih =>
    have hqt : q ∈ t := hs (mem_insert_self _ _)
    have hqp : q ≠ p := fun he => hp (he ▸ hqt)
    obtain ⟨w, hw⟩ := ih (fun _ hc => hs (mem_insert_of_mem hc))
    let m := s.card + 1
    have hm : 0 < m := Nat.zero_lt_succ _
    obtain ⟨i, hi⟩ := short_row m hm (Fintype.card_fin _) (fun j => lengthOn t (w j)) hw.cost
    have hz (j) : w j q = 0 := (hw.outside j q hqs hqp).trans (hb q hqt)
    let e : Fin (2*((insert q s).card+1)) ≃ (Rest i ⊕ Fin 3) :=
      Fintype.equivOfCardEq (by
        simp [Rest, Finset.card_insert_of_notMem hqs, m]
        omega)
    refine ⟨fun j => children w i q (e j), ?_⟩
    constructor
    · intro a b hab
      exact frame_children hw.frame i q hz _ _ (e.injective.ne hab)
    · rw [e.sum_comp, sum_children w i q (hz i), hw.parity_sum]
    · rw [e.sum_comp (fun j => lengthOn t (children w i q j)), cost_children t w i q hqt (hz i),
        Finset.card_insert_of_notMem hqs]
      change _ ≤ forestCost (m+1)
      rw [forest_step hm]
      have hc := hw.cost
      change (∑ j, lengthOn t (w j)) ≤ forestCost m at hc
      omega
    · intro j
      cases he : e j with
      | inl a => exact hw.pivot a.val
      | inr k => simpa [children, Function.update_of_ne hqp.symm] using hw.pivot i
    · intro j c hc hcp
      obtain ⟨hcq, hcs⟩ : c ≠ q ∧ c ∉ s := by simpa using hc
      cases he : e j with
      | inl a => exact hw.outside a.val c hcs hcp
      | inr k => simpa [children, Function.update_of_ne hcq] using hw.outside i c hcs hcp

private lemma one_upper {n} (p : Fin n) :
    ∃ v, OneParity p v ∧ residualWeight {p} v ≤ forestCost n := by
  classical
  let t : Finset (Fin n) := univ \ {p}
  have hp : p ∉ t := by simp [t]
  have ht : t.card+1 = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({p} : Finset (Fin n)))
    simpa [t] using this
  obtain ⟨w, hw⟩ := build_block p 0 t hp (by simp) t (by rfl) n ht
  let v : Family n := fun i => toPauli (w i)
  refine ⟨v, ⟨(frame_iff v).mpr ?_, letters_injective ?_⟩, ?_⟩
  · simpa only [v, letters_toPauli] using hw.frame
  · simpa only [letters_parity, v, letters_toPauli, letters_zAt] using hw.parity_sum
  · simpa only [residual_eq, v, letters_toPauli, t] using hw.cost

/-- The up block carries the down pivot's Z tag. The down block carries
the identity on the up pivot and on every up spectator. -/
private lemma spin_upper {u d} (hu : 0 < u) (hd : 0 < d) (p q : Fin (u+d)) (hpq : p ≠ q) :
    ∃ v, SpinParities u d p q v ∧ residualWeight {p,q} v ≤ forestCost u + forestCost d := by
  classical
  let t : Finset (Fin (u+d)) := univ \ {p,q}
  have hpt : p ∉ t := by simp [t]
  have hqt : q ∉ t := by simp [t]
  have ht : t.card + 2 = u+d := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({p,q} : Finset (Fin (u+d))))
    simpa [t, hpq] using this
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq (s := t) (n := u-1) (by omega)
  let r := t \ s
  have hr : r ⊆ t := Finset.sdiff_subset
  have hrc : r.card + 1 = d := by
    have := Finset.card_sdiff_add_card_eq_card hs
    dsimp [r]; omega
  have hz : ∀ c ∈ t, pin q c = 0 := by
    intro c hc
    simp [pin, show c ≠ q from fun he => hqt (he ▸ hc)]
  obtain ⟨wu, U⟩ := build_block p (pin q) t hpt hz s hs u (by omega)
  obtain ⟨wd, D⟩ := build_block q 0 t hqt (by simp) r hr d hrc
  have cross (i j) : pairing (wu i) (wd j) = 1 := by
    unfold pairing
    rw [Finset.sum_eq_single q]
    · have h := U.outside i q (fun hc => hqt (hs hc)) hpq.symm
      simp [h, pin, Z, localPair, D.pivot]
    · intro c _ hcq
      by_cases hc : c ∈ r
      · obtain ⟨hct, hcs⟩ := Finset.mem_sdiff.mp hc
        have hcp : c ≠ p := fun he => hpt (he ▸ hct)
        simp [U.outside i c hcs hcp, pin, hcq]
      · simp [D.outside j c hc hcq]
    · simp
  let rows := Sum.elim wu wd
  have hf : Frame rows := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact U.frame i j (fun he => hab (congrArg Sum.inl he))
      | inr j => exact cross i j
    | inr i =>
      cases b with
      | inl j => exact (pairing_comm _ _).trans (cross j i)
      | inr j => exact D.frame i j (fun he => hab (congrArg Sum.inr he))
  let e := labels u d
  let v : Family (u+d) := fun i => toPauli (rows (e.symm i))
  refine ⟨v, ⟨(frame_iff v).mpr ?_, hpq, letters_injective ?_, letters_injective ?_⟩, ?_⟩
  · intro a b hab; simpa [v] using hf _ _ (e.symm.injective.ne hab)
  · rw [letters_parity, sum_up, letters_zAt]
    simpa [v, e, rows] using U.parity_sum
  · rw [letters_parity, sum_down, letters_zAt]
    simpa [v, e, rows] using D.parity_sum
  · rw [residual_eq, ← e.sum_comp, Fintype.sum_sum_type]
    simpa [v, rows, t] using Nat.add_le_add U.cost D.cost

theorem solution : TaperedMajoranaWeightTarget := by
  constructor
  · intro n p
    obtain ⟨v, hv, hc⟩ := one_upper p
    exact ⟨⟨⟨v, hv, hc.antisymm (one_lower p hv)⟩, fun _ => one_lower p⟩,
      fun _ => one_exchange⟩
  · intro u d hu hd p q hpq
    obtain ⟨v, hv, hc⟩ := spin_upper hu hd p q hpq
    exact ⟨⟨v, hv, hc.antisymm (spin_lower hu hd hv)⟩, fun _ => spin_lower hu hd⟩


end TaperedMajoranaWeight
