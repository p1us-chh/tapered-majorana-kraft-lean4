module

public import DeepDiveExpansionFollowup2.Target
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort
import all TaperedMajoranaWeight.Proof

@[expose] public section

namespace DeepDiveExpansionFollowup2

open TaperedMajoranaWeight Finset
open scoped BigOperators

@[simp] private lemma mem_rows {n k} (L : Layout n k) (b i) :
    i ∈ L.rows b ↔ L.block i = b := by simp [Layout.rows]

@[simp] private lemma mem_pins {n k} (L : Layout n k) (q) :
    q ∈ L.pins ↔ ∃ b, L.pivot b = q := by simp [Layout.pins]

private abbrev mass (d : ℕ) : ℚ := (1/3 : ℚ)^d

private lemma mass_pos (d : ℕ) : 0 < mass d := by unfold mass; positivity

private lemma mass_anti {d e : ℕ} (h : d ≤ e) : mass e ≤ mass d :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private lemma mass_strict {d e : ℕ} (h : d < e) : mass e < mass d :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

private lemma actual_capacity {n k} (L : Layout n k) (hv : L.Valid)
    {v : Family n} (hp : L.Pinned v) (b : Fin k) :
    L.kraft (fun i => (L.residualSites (v i)).card) b ≤ 2 := by
  classical
  let w i := letters (v i)
  have hx (i) (c) : (w i (L.pivot c)).1 = if L.block i = c then 1 else 0 := by
    simpa [w] using block_x hp.1 (Nat.even_iff.mpr (hv c).2) (hp.2 c) i
  unfold Layout.kraft Layout.residualSites
  simp_rw [← lengthOn_eq]
  apply TaperedMajoranaWeight.kraft _ _ w ((frame_iff v).mp hp.1)
    (fun i => (w i (L.pivot b)).2)
  intro i hi j hj htag q hq
  obtain ⟨c, rfl⟩ := (mem_pins L q).mp (by simpa using hq)
  have hxi := hx i c
  have hxj := hx j c
  rw [(mem_rows L b i).mp hi] at hxi
  rw [(mem_rows L b j).mp hj] at hxj
  by_cases h : b = c
  · subst c
    rw [show w i (L.pivot b) = w j (L.pivot b) from Prod.ext (hxi.trans hxj.symm) htag]
    exact localPair_self _
  · simp [localPair, hxi, hxj, h]

private lemma necessary {n k} (L : Layout n k) (hv : L.Valid) {cap : Budget n}
    (hf : L.Feasible cap) (b : Fin k) : L.kraft cap b ≤ 2 := by
  obtain ⟨v, hp, hc⟩ := hf
  exact (Finset.sum_le_sum (fun i _ => mass_anti (hc i))).trans (actual_capacity L hv hp b)

private lemma thirds_parity {I : Type*} (s : Finset I) (f : I → ℕ) :
    (∑ i ∈ s, 3^(f i) : ℕ) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h : (3 ^ f i) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.add_mod, h, ih]
    omega

/-- After removing three deepest rows, the other rows use an odd number of
units at the shallowest of the three depths. The available space is odd too.
It strictly exceeds one unit, so a parent costing three units fits. -/
private lemma parent_budget {I : Type*} [Fintype I] (f : I → ℕ) (d : ℕ)
    (hodd : Fintype.card I % 2 = 1) (hle : ∀ i, f i ≤ d)
    (h : (∑ i, mass (f i)) + mass d < 2) :
    0 < d ∧ (∑ i, mass (f i)) + mass (d-1) ≤ 2 := by
  let used := ∑ i, (3 : ℕ)^(d - f i)
  have hu : used % 2 = 1 := (thirds_parity univ _).trans (by simpa using hodd)
  have scaled : (used : ℚ) * mass d = ∑ i, mass (f i) := by
    simp only [used, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hle i)
    rw [he, Nat.add_sub_cancel_left, mass, pow_add, mul_left_comm, cancel_thirds, mul_one]
  have small : used + 1 < 2 * 3^d := by
    have hr : (used : ℚ) + 1 < 2 * (3 : ℚ)^d := by
      apply (mul_lt_mul_iff_of_pos_right (mass_pos d)).mp
      rw [add_mul, one_mul, mul_assoc, cancel_thirds, mul_one, scaled]
      exact h
    exact_mod_cast hr
  have room : used + 3 ≤ 2 * 3^d := by omega
  have hd : 0 < d := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at room
  refine ⟨hd, ?_⟩
  have step : mass (d-1) = 3 * mass d := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_sub_one, mass, pow_succ]
    ring
  rw [step, ← scaled, ← add_mul]
  calc
    _ ≤ (2 * (3 : ℚ)^d) * mass d := by
      apply mul_le_mul_of_nonneg_right _ (mass_pos d).le
      exact_mod_cast room
    _ = 2 := by rw [mul_assoc, cancel_thirds, mul_one]

/-- A single specified site has local symplectic pairing one. -/
private def Solo {C : Type*} [DecidableEq C] (u v : Word C) : Prop :=
  ∃ p, ∀ q, localPair (u q) (v q) = if q = p then 1 else 0

private lemma Solo.symm {C : Type*} [DecidableEq C] {u v : Word C}
    (h : Solo u v) : Solo v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun q => ((by decide : ∀ a b : Letter, localPair a b = localPair b a) _ _).trans (hp q)⟩

private lemma Solo.update_right {C : Type*} [DecidableEq C] {u v : Word C}
    (h : Solo u v) {q : C} (hz : u q = 0) (a : Letter) :
    Solo u (Function.update v q a) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun c => Eq.trans ?_ (hp c)⟩
  by_cases hc : c = q
  · subst c; simp [hz]
  · simp [Function.update_of_ne hc]

private lemma solo_siblings {C : Type*} [DecidableEq C] (w : Word C) (p : C)
    {a b : Letter} (h : localPair a b = 1) :
    Solo (Function.update w p a) (Function.update w p b) := by
  refine ⟨p, fun q => ?_⟩
  by_cases hq : q = p
  · subst q; simp [h]
  · simp [hq]

private lemma solo_conflicts {n} {u v : Word (Fin n)} (h : Solo u v) :
    (conflicts (toPauli u) (toPauli v)).card = 1 := by
  obtain ⟨p, hp⟩ := h
  suffices conflicts (toPauli u) (toPauli v) = {p} by simp [this]
  ext q
  have letter_test : ∀ a b : Letter,
      ((decide (a.1 = 1) && decide (b.2 = 1)) !=
        (decide (a.2 = 1) && decide (b.1 = 1))) = true ↔ localPair a b = 1 := by decide
  simp only [conflicts, mem_filter, mem_univ, true_and, mem_singleton, toPauli, letter_test, hp]
  by_cases he : q = p <;> simp [he]

private lemma one_frame {n} {v : Family n} (h : OneConflict v) : IsFrame v := by
  intro i j hij
  change ((conflicts (v i) (v j)).card % 2 == 1) = true
  rw [h i j hij]
  decide

/-- A two-root block uses sites in `s` for its branches. The fixed word
outside the block supplies the Z letters on earlier pivots. -/
private structure Built {I C : Type} [Fintype I] [DecidableEq C]
    (s t : Finset C) (p : C) (base : Word C) (cap : I → ℕ) (w : I → Word C) : Prop where
  single : ∀ i j, i ≠ j → Solo (w i) (w j)
  parity_sum : ∑ i, w i = pin p
  bound : ∀ i, lengthOn t (w i) ≤ cap i
  tight : ∑ i, mass (lengthOn t (w i)) = 2
  pivot : ∀ i, (w i p).1 = 1
  outside : ∀ i c, c ∉ s → c ≠ p → w i c = base c

private lemma Built.reindex {I J C : Type} [Fintype I] [Fintype J] [DecidableEq C]
    {s t : Finset C} {p : C} {base : Word C} {cap : I → ℕ} {w : I → Word C}
    (h : Built s t p base cap w) (e : J ≃ I) :
    Built s t p base (fun i => cap (e i)) (fun i => w (e i)) where
  single i j hij := h.single (e i) (e j) (e.injective.ne hij)
  parity_sum := (e.sum_comp w).trans h.parity_sum
  bound i := h.bound (e i)
  tight := (e.sum_comp (fun j => mass (lengthOn t (w j)))).trans h.tight
  pivot i := h.pivot (e i)
  outside i := h.outside (e i)

private lemma two_roots {C : Type} [DecidableEq C] (p : C) (base : Word C)
    (t : Finset C) (hp : p ∉ t) (hb : ∀ q ∈ t, base q = 0) (cap : Fin 2 → ℕ) :
    Built ∅ t p base cap (fun i => Function.update base p (rootLetter i)) := by
  have hl (i) : lengthOn t (Function.update base p (rootLetter i)) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    have hqp : q ≠ p := fun e => hp (e ▸ hq)
    simp [hqp, hb q hq, site]
  constructor
  · intro i j hij
    apply solo_siblings
    exact (by decide : ∀ i j, i ≠ j → localPair (rootLetter i) (rootLetter j) = 1) i j hij
  · funext q
    rw [Finset.sum_apply, Fin.sum_univ_two]
    by_cases h : q = p
    · subst q; simp only [Function.update_self, pin, ite_true]; decide
    · simp only [Function.update_of_ne h, pin, ite_eq_right h]
      exact (by decide : ∀ a : Letter, a + a = 0) _
  · intro i; simp [hl]
  · simp [hl, mass]
  · intro i
    rw [Function.update_self]
    exact (by decide : ∀ i, (rootLetter i).1 = 1) i
  · intro i c _ hc
    exact Function.update_of_ne hc _ _

private def branchRows {I C : Type} [DecidableEq C] (w : I ⊕ Unit → Word C) (q : C) :
    I ⊕ Fin 3 → Word C :=
  Sum.elim (fun i => w (.inl i)) (fun k => Function.update (w (.inr ())) q (axis k))

private lemma Built.branch {I C : Type} [Fintype I] [DecidableEq C]
    {s t : Finset C} {p q : C} {base : Word C} {f : I → ℕ} {g : Fin 3 → ℕ}
    {d : ℕ} {w : I ⊕ Unit → Word C}
    (h : Built s t p base (Sum.elim f (fun _ => d-1)) w)
    (hd : 0 < d) (hg : ∀ k, d ≤ g k) (hqt : q ∈ t) (hqp : q ≠ p)
    (hz : ∀ i, w i q = 0) :
    Built (insert q s) t p base (Sum.elim f g) (branchRows w q) := by
  let parent := w (.inr ())
  have lengths (k) : lengthOn t (Function.update parent q (axis k)) = lengthOn t parent + 1 :=
    length_child t parent q hqt (hz _) k
  constructor
  · intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · exact h.single _ _ (fun e => hij (congrArg Sum.inl (Sum.inl.inj e)))
    · exact (h.single (.inl i) (.inr ()) (by simp)).update_right (hz _) _
    · exact ((h.single (.inl j) (.inr ()) (by simp)).update_right (hz _) _).symm
    · apply solo_siblings
      exact (by decide : ∀ i j, i ≠ j → localPair (axis i) (axis j) = 1) i j
        (fun e => hij (congrArg Sum.inr e))
  · have sum3 : ∑ k : Fin 3, Function.update parent q (axis k) = parent := by
      funext c
      rw [Finset.sum_apply, Fin.sum_univ_three]
      by_cases he : c = q
      · subst c; simp only [Function.update_self, parent, hz]; decide
      · simp only [Function.update_of_ne he]
        exact (by decide : ∀ l : Letter, l+l+l = l) _
    rw [Fintype.sum_sum_type]
    change (∑ i, w (.inl i)) + (∑ k : Fin 3, Function.update parent q (axis k)) = _
    rw [sum3]
    simpa only [Fintype.sum_sum_type, Fintype.sum_unique] using h.parity_sum
  · rintro (i | k)
    · exact h.bound (.inl i)
    · change lengthOn t (Function.update parent q (axis k)) ≤ g k
      rw [lengths]
      have hpar : lengthOn t parent ≤ d - 1 := h.bound (.inr ())
      have := hg k
      omega
  · rw [Fintype.sum_sum_type]
    change (∑ i, mass (lengthOn t (w (.inl i)))) +
      (∑ k : Fin 3, mass (lengthOn t (Function.update parent q (axis k)))) = _
    simp_rw [lengths]
    have split_mass (e : ℕ) : (∑ _ : Fin 3, mass (e+1)) = mass e := by
      rw [Fin.sum_univ_three]
      simp only [mass, pow_succ]
      ring
    rw [split_mass]
    simpa only [Fintype.sum_sum_type, Fintype.sum_unique] using h.tight
  · rintro (i | k)
    · exact h.pivot _
    · simpa only [branchRows, Sum.elim_inr, Function.update_of_ne hqp.symm] using h.pivot (.inr ())
  · intro i c hc hcp
    obtain ⟨hcq, hcs⟩ : c ≠ q ∧ c ∉ s := by simpa using hc
    rcases i with i | k
    · exact h.outside _ _ hcs hcp
    · simpa only [branchRows, Sum.elim_inr, Function.update_of_ne hcq] using
        h.outside (.inr ()) c hcs hcp

/-- Relabel in increasing order of cap and detach the final three entries. -/
private lemma deepest_three {I : Type} [Fintype I] (cap : I → ℕ) (r : ℕ)
    (hc : Fintype.card I = r+3) :
    ∃ e : Fin r ⊕ Fin 3 ≃ I,
      (∀ i, cap (e (.inl i)) ≤ cap (e (.inr 0))) ∧
      (∀ k, cap (e (.inr 0)) ≤ cap (e (.inr k))) := by
  let labels := (Fintype.equivFinOfCardEq hc).symm
  let f := fun j => cap (labels j)
  let e := (@finSumFinEquiv r 3).trans ((Tuple.sort f).trans labels)
  have hm := Tuple.monotone_sort f
  refine ⟨e, fun i => hm (a := Fin.castAdd 3 i) (b := Fin.natAdd r 0) ?_,
    fun k => hm (a := Fin.natAdd r 0) (b := Fin.natAdd r k) ?_⟩
  · change i.val ≤ r + 0
    omega
  · change r + 0 ≤ r + k.val
    omega

private lemma build_forest {C : Type} [DecidableEq C] (p : C) (base : Word C)
    (t : Finset C) (hp : p ∉ t) (hb : ∀ q ∈ t, base q = 0) (s : Finset C) (hs : s ⊆ t) :
    ∀ (I : Type) [Fintype I] (cap : I → ℕ), Fintype.card I = 2*(s.card+1) →
      (∑ i, mass (cap i)) ≤ 2 → ∃ w, Built s t p base cap w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro I _ cap hc _
    let e : I ≃ Fin 2 := Fintype.equivFinOfCardEq (by simpa using hc)
    exact ⟨_, by simpa using (two_roots p base t hp hb (fun j => cap (e.symm j))).reindex e⟩
  | @insert q s hqs ih =>
    intro I _ cap hc hmass
    let r := 2*s.card + 1
    have hcard : Fintype.card I = r+3 := by
      rw [card_insert_of_notMem hqs] at hc
      dsimp [r]; omega
    obtain ⟨e, hleft, hright⟩ := deepest_three cap r hcard
    let f (i : Fin r) := cap (e (.inl i))
    let g (k : Fin 3) := cap (e (.inr k))
    have hfull : (∑ i, mass (f i)) + (∑ k, mass (g k)) ≤ 2 := by
      rw [← e.sum_comp (fun x => mass (cap x)), Fintype.sum_sum_type] at hmass
      exact hmass
    rw [Fin.sum_univ_three] at hfull
    have hsmall : (∑ i, mass (f i)) + mass (g 0) < 2 := by
      linarith [mass_pos (g 1), mass_pos (g 2)]
    obtain ⟨hd, hparent⟩ := parent_budget f (g 0) (by simp [r]) hleft hsmall
    let cap' : Fin r ⊕ Unit → ℕ := Sum.elim f (fun _ => g 0 - 1)
    have hcard' : Fintype.card (Fin r ⊕ Unit) = 2*(s.card+1) := by simp [r]; omega
    have hmass' : (∑ j, mass (cap' j)) ≤ 2 := by
      simpa only [Fintype.sum_sum_type, Fintype.sum_unique, cap', Sum.elim_inl, Sum.elim_inr]
        using hparent
    obtain ⟨w, hw⟩ := ih (fun _ hc' => hs (mem_insert_of_mem hc')) _ cap' hcard' hmass'
    have hqt := hs (mem_insert_self q s)
    have hqp : q ≠ p := fun h => hp (h ▸ hqt)
    have hz (i) := (hw.outside i q hqs hqp).trans (hb q hqt)
    have H := hw.branch hd hright hqt hqp hz
    have hcap : Sum.elim f g = fun j => cap (e j) := by funext j; cases j <;> rfl
    rw [hcap] at H
    exact ⟨_, by simpa using H.reindex e.symm⟩

/-- A block of twice `m` rows needs exactly `m-1` branch sites. -/
private lemma allocate {n k} (L : Layout n k) (hv : L.Valid) :
    ∃ s : Fin k → Finset (Fin n), (∀ b, s b ⊆ univ \ L.pins) ∧
      (∀ b, (L.rows b).card = 2*((s b).card+1)) ∧
      ∀ b c, b ≠ c → Disjoint (s b) (s c) := by
  classical
  let slots (b : Fin k) := (L.rows b).card / 2 - 1
  have counts (b) : (L.rows b).card = 2*(slots b+1) := by
    obtain ⟨hp, he⟩ := hv b
    dsimp [slots]; omega
  have total : 2*n = 2*((∑ b, slots b)+k) := calc
    2*n = ∑ b, (L.rows b).card := by
      simpa only [Layout.rows, card_univ, Fintype.card_fin] using
        (card_eq_sum_card_fiberwise (f := L.block) (s := univ) (t := univ)
          (fun i _ => mem_univ (L.block i)))
    _ = ∑ b, 2*(slots b+1) := sum_congr rfl (fun b _ => counts b)
    _ = _ := by rw [← Finset.mul_sum]; simp [sum_add_distrib]
  let t := univ \ L.pins
  have ht : t.card + k = n := by
    simpa [t, Layout.pins] using card_sdiff_add_card_eq_card (subset_univ L.pins)
  let e : (Σ b, Fin (slots b)) ≃ ↥t := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe]
    omega)
  let emb (b : Fin k) : Fin (slots b) ↪ Fin n :=
    ⟨fun i => (e ⟨b,i⟩).val, fun i j h => by
      have he : (⟨b,i⟩ : Σ a, Fin (slots a)) = ⟨b,j⟩ := e.injective (Subtype.ext h)
      simpa using he⟩
  refine ⟨fun b => univ.map (emb b), ?_, ?_, ?_⟩
  · intro b q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    exact (e ⟨b,i⟩).property
  · intro b; simpa using counts b
  · intro b c hbc
    apply Finset.disjoint_left.mpr
    intro q hb hc
    obtain ⟨i, _, rfl⟩ := mem_map.mp hb
    obtain ⟨j, _, hj⟩ := mem_map.mp hc
    exact hbc (congrArg Sigma.fst (e.injective (Subtype.ext hj.symm)))

private def tagWord {n k} (L : Layout n k) (b : Fin k) : Word (Fin n) :=
  fun q => if ∃ a, a < b ∧ L.pivot a = q then Z else 0

private lemma tag_pivot {n k} (L : Layout n k) (b a) :
    tagWord L b (L.pivot a) = if a < b then Z else 0 := by simp [tagWord]

private lemma tag_spectator {n k} (L : Layout n k) (b q) (hq : q ∈ univ \ L.pins) :
    tagWord L b q = 0 := by
  apply ite_eq_right
  rintro ⟨a, _, ha⟩
  exact (mem_sdiff.mp hq).2 ((mem_pins L q).mpr ⟨a, ha⟩)

private lemma realize {n k} (L : Layout n k) (hv : L.Valid) {cap : Budget n}
    (hk : ∀ b, L.kraft cap b ≤ 2) :
    ∃ v, L.Meets v cap ∧ L.DisjointSpectators v ∧ OneConflict v ∧
      ∀ b, L.kraft (fun i => (L.residualSites (v i)).card) b = 2 := by
  classical
  let t := univ \ L.pins
  have unpinned (a) : L.pivot a ∉ t := by simp [t]
  obtain ⟨s, hs, counts, sep⟩ := allocate L hv
  have forests (b) : ∃ w : L.rows b → Word (Fin n),
      Built (s b) t (L.pivot b) (tagWord L b) (fun i => cap i.val) w := by
    exact build_forest _ _ t (unpinned b) (tag_spectator L b) (s b) (hs b)
      ↥(L.rows b) (fun i => cap i.val) ((Fintype.card_coe _).trans (counts b))
      ((Finset.sum_coe_sort _ (fun i => mass (cap i))).le.trans (hk b))
  choose W H using forests
  let whole (i : Fin (2*n)) := W (L.block i) ⟨i, (mem_rows L _ _).mpr rfl⟩
  have restrict (b) (i : L.rows b) : whole i.val = W b i := by
    obtain ⟨i, hi⟩ := i
    obtain rfl := (mem_rows L b i).mp hi
    rfl
  have foreign (b) (i : L.rows b) (a) (hab : a ≠ b) :
      W b i (L.pivot a) = if a < b then Z else 0 := by
    rw [(H b).outside i _ (fun h => unpinned a (hs b h)) (L.pivot.injective.ne hab), tag_pivot]
  have off (b) (i : L.rows b) (q) (hqt : q ∈ t) (hq : q ∉ s b) : W b i q = 0 := by
    have hqp : q ≠ L.pivot b := fun he => unpinned b (he ▸ hqt)
    exact ((H b).outside i q hq hqp).trans (tag_spectator L b q hqt)
  have cross (b c) (hbc : b < c) (i : L.rows b) (j : L.rows c) : Solo (W b i) (W c j) := by
    refine ⟨L.pivot b, fun q => ?_⟩
    by_cases hpin : q ∈ L.pins
    · obtain ⟨a, rfl⟩ := (mem_pins L q).mp hpin
      by_cases hab : a = b
      · subst a
        simp [foreign c j b hbc.ne, hbc, localPair, Z, (H b).pivot]
      by_cases hac : a = c
      · subst a
        simp [foreign b i c hbc.ne.symm, not_lt_of_ge hbc.le, hbc.ne.symm]
      · simp only [foreign b i a hab, foreign c j a hac, EmbeddingLike.apply_eq_iff_eq,
          ite_eq_right hab]
        split_ifs <;> simp
    · have hqt : q ∈ t := mem_sdiff.mpr ⟨mem_univ _, hpin⟩
      have hqb : q ≠ L.pivot b := fun he => unpinned b (he ▸ hqt)
      rw [ite_eq_right hqb]
      by_cases hq : q ∈ s b
      · rw [off c j q hqt (Finset.disjoint_left.mp (sep b c hbc.ne) hq), localPair_zero]
      · rw [off b i q hqt hq, zero_localPair]
  let v : Family n := fun i => toPauli (whole i)
  have single : OneConflict v := by
    intro i j hij
    apply solo_conflicts
    rcases lt_trichotomy (L.block i) (L.block j) with h | h | h
    · exact cross _ _ h _ _
    · let jj : L.rows (L.block i) := ⟨j, (mem_rows L _ _).mpr h.symm⟩
      change Solo (whole i) (whole j)
      rw [show whole j = W (L.block i) jj from restrict _ jj]
      exact (H _).single _ _ (fun e => hij (congrArg Subtype.val e))
    · exact (cross _ _ h _ _).symm
  have parity_ok (b) : parity v (L.rows b) = zAt (L.pivot b) := by
    apply letters_injective
    simp only [letters_parity, v, letters_toPauli, letters_zAt]
    rw [← Finset.sum_coe_sort]
    simpa only [restrict] using (H b).parity_sum
  have length_eq (i) : (L.residualSites (v i)).card = lengthOn t (whole i) := by
    simpa only [Layout.residualSites, v, letters_toPauli, t] using (lengthOn_eq L.pins (v i)).symm
  have within (b) (i : L.rows b) : L.residualSites (v i.val) ⊆ s b := by
    intro q hq
    obtain ⟨hsupp, hpin⟩ := mem_sdiff.mp hq
    by_contra h
    have hz : whole i.val q = 0 := by
      rw [restrict, off b i q (mem_sdiff.mpr ⟨mem_univ _, hpin⟩) h]
    simp [v, support, toPauli, hz] at hsupp
  refine ⟨v, ⟨⟨one_frame single, parity_ok⟩, fun i => (length_eq i).le.trans ((H _).bound _)⟩,
    ?_, single, ?_⟩
  · intro i j hij
    exact (sep _ _ hij).mono (within _ ⟨i, (mem_rows L _ _).mpr rfl⟩)
      (within _ ⟨j, (mem_rows L _ _).mpr rfl⟩)
  · intro b
    unfold Layout.kraft
    rw [← Finset.sum_coe_sort]
    simpa only [length_eq, restrict, mass] using (H b).tight

theorem solution : DeepDiveExpansionFollowup2Target := by
  intro n k L hv cap
  have feasible : L.Feasible cap ↔ ∀ b, L.kraft cap b ≤ 2 := by
    refine ⟨necessary L hv, fun h => ?_⟩
    obtain ⟨v, hm, _⟩ := realize L hv h
    exact ⟨v, hm⟩
  refine ⟨feasible, fun hf => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨v, hm, hd, hs, _⟩ := realize L hv (feasible.mp hf)
    exact ⟨v, hm, hd, hs⟩
  · rintro ⟨hf, hmin⟩
    obtain ⟨v, hm, _, _, ht⟩ := realize L hv (feasible.mp hf)
    simpa only [hmin v hm] using ht
  · intro ht
    refine ⟨feasible.mpr (fun b => (ht b).le), ?_⟩
    intro v hm i
    apply le_antisymm (hm.2 i)
    by_contra! hlt
    let b := L.block i
    have hsum : L.kraft cap b < L.kraft (fun j => (L.residualSites (v j)).card) b :=
      Finset.sum_lt_sum (fun j _ => mass_anti (hm.2 j))
        ⟨i, (mem_rows L b i).mpr rfl, mass_strict hlt⟩
    exact (not_lt_of_ge ((actual_capacity L hv hm.1 b).trans_eq (ht b).symm)) hsum

end DeepDiveExpansionFollowup2
