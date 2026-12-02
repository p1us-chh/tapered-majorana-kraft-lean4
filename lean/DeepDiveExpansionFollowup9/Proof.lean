module

public import DeepDiveExpansionFollowup9.Target
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import all TaperedMajoranaWeight.Proof
import all DeepDiveExpansionFollowup2.Proof

@[expose] public section

namespace DeepDiveExpansionFollowup9

open TaperedMajoranaWeight DeepDiveExpansionFollowup2 Finset SimpleGraph

/-! For necessity, a localized bilinear is represented by its residual word `delta`.
Incident edges anticommute, so they must use the same site. In a block with more
than four labels, disjoint edges on that site would have equal residual words.
A bilinear joining one endpoint to a fifth label distinguishes them. -/

private lemma letters_cancel (a b : Letter) : a + b = 0 ↔ a = b :=
  (by decide : ∀ x y : Letter, x + y = 0 ↔ x = y) a b

private def differences {C : Type*} (t : Finset C) (a b : Word C) :=
  t.filter fun q => a q ≠ b q

private lemma weight_eq {n k} (L : Layout n k) (v : Family n) {i j} (hij : i ≠ j) :
    pairWeight L v i j =
      (differences (univ \ L.pins) (letters (v i)) (letters (v j))).card := by
  rw [pairWeight, Layout.residualSites, ← lengthOn_eq, letters_parity, sum_pair hij]
  simp only [lengthOn, site, Pi.add_apply, letters_cancel, differences, Finset.sum_boole,
    Nat.cast_id, ne_eq, letters_cancel]

/-- Masking the pivot letters lets all subsequent pairings use the original register. -/
private def observed {n k} (L : Layout n k) (v : Family n) (i : Fin (2*n)) : Word (Fin n) :=
  fun q => if q ∈ L.pins then 0 else letters (v i) q

private def delta {n k} (L : Layout n k) (v : Family n) (i j : Fin (2*n)) :=
  observed L v i + observed L v j

private def AtSite {C : Type*} (w : Word C) (q : C) : Prop :=
  w q ≠ 0 ∧ ∀ r, r ≠ q → w r = 0

private lemma weight_one {n k} (L : Layout n k) (v : Family n) {i j} (hij : i ≠ j) :
    pairWeight L v i j = 1 ↔ ∃ q, AtSite (delta L v i j) q := by
  rw [weight_eq L v hij, card_eq_one]
  have mem (q) : q ∈ differences (univ \ L.pins) (letters (v i)) (letters (v j)) ↔
      delta L v i j q ≠ 0 := by
    by_cases h : q ∈ L.pins <;> simp [differences, observed, delta, h, letters_cancel]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, (mem q).mp (hq ▸ mem_singleton_self q), fun r hr => ?_⟩
    by_contra hn
    simpa [hq, hr] using (mem r).mpr hn
  · rintro ⟨q, hn, hz⟩
    refine ⟨q, Finset.ext fun r => ?_⟩
    by_cases h : r = q
    · subst r; simp [mem, hn]
    · simp [mem, h, hz r h]

private lemma pairing_add' {C : Type*} [Fintype C] (a b c : Word C) :
    pairing (a+b) c = pairing a c + pairing b c := by
  simp only [pairing, localPair, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul,
    ← Finset.sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

private lemma pivot_x {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    (i b) : (letters (v i) (L.pivot b)).1 = if L.block i = b then 1 else 0 := by
  simpa only [mem_rows] using block_x hp.1 (Nat.even_iff.mpr (hv b).2) (hp.2 b) i

/-- The residual commutator of two allowed bilinears is their intersection parity. -/
private lemma delta_pair {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {a b i j} (hab : L.block a = L.block b) (hij : L.block i = L.block j) (hne : i ≠ j) :
    pairing (delta L v a b) (delta L v i j) =
      (if a ∈ ({i,j} : Finset _) then 1 else 0) + (if b ∈ ({i,j} : Finset _) then 1 else 0) := by
  have evenPair : Even ({i,j} : Finset _).card := by simp [hne]
  calc
    _ = pairing (letters (v a) + letters (v b)) (letters (v i) + letters (v j)) := by
      apply sum_congr rfl
      intro q _
      by_cases h : q ∈ L.pins
      · obtain ⟨t, rfl⟩ := (mem_pins L q).mp h
        simp only [delta, Pi.add_apply, observed, ite_eq_left h, add_zero,
          localPair, Prod.fst_add, Prod.snd_add, pivot_x hv hp, hab, hij]
        split_ifs <;> simp [show (1:Bit) + 1 = 0 by decide]
      · simp [delta, observed, h]
    _ = _ := by
      rw [← sum_pair hne (f := fun l => letters (v l)), ← letters_parity, pairing_add',
        frame_pair_sum v hp.1 _ evenPair, frame_pair_sum v hp.1 _ evenPair]

private lemma at_pairing {C : Type*} [Fintype C] [DecidableEq C] {w u : Word C} {q : C}
    (hw : AtSite w q) : pairing w u = localPair (w q) (u q) := by
  unfold pairing
  exact sum_eq_single q (fun r _ hr => by simp [hw.2 r hr]) (by simp)

private lemma same_site {C : Type*} [Fintype C] [DecidableEq C] {w u : Word C} {q r : C}
    (hw : AtSite w q) (hu : AtSite u r) (h : pairing w u = 1) : q = r := by
  by_contra hn
  simp [at_pairing hw, hu.2 q hn] at h

private lemma equal_of_commuting {C : Type*} [Fintype C] [DecidableEq C] {w u : Word C} {q : C}
    (hw : AtSite w q) (hu : AtSite u q) (h : pairing w u = 0) : w = u := by
  funext r
  by_cases hr : r = q
  · subst r
    exact (by decide : ∀ a b : Letter, a ≠ 0 → b ≠ 0 → localPair a b = 0 → a = b)
      _ _ hw.1 hu.1 ((at_pairing hw).symm.trans h)
  · rw [hw.2 r hr, hu.2 r hr]

private lemma touch {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {i j l} (ij : (oneSiteGraph L v).Adj i j) (jl : (oneSiteGraph L v).Adj j l)
    (hil : i ≠ l) : pairing (delta L v i j) (delta L v j l) = 1 := by
  rw [delta_pair hv hp ij.2.1 jl.2.1 jl.1]
  simp [ij.1, hil]

private lemma local_trans {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {i j l} (ij : (oneSiteGraph L v).Adj i j) (jl : (oneSiteGraph L v).Adj j l)
    (hil : i ≠ l) : (oneSiteGraph L v).Adj i l := by
  obtain ⟨q,hq⟩ := (weight_one L v ij.1).mp ij.2.2
  obtain ⟨r,hr⟩ := (weight_one L v jl.1).mp jl.2.2
  have comm := touch hv hp ij jl hil
  obtain rfl := same_site hq hr comm
  refine ⟨hil, ij.2.1.trans jl.2.1, (weight_one L v hil).mpr ⟨q, ?_, ?_⟩⟩
  · intro hz
    have e := (letters_cancel _ _).mp hz
    have eqat : delta L v i j q = delta L v j l q := by
      change observed L v i q + _ = _ + observed L v l q
      rw [e, add_comm]
    simp [at_pairing hq, eqat] at comm
  · intro s hs
    exact (letters_cancel _ _).mpr (((letters_cancel _ _).mp (hq.2 s hs)).trans
      ((letters_cancel _ _).mp (hr.2 s hs)))

private lemma reach_local {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {G : InteractionGraph n} (hg : G ≤ oneSiteGraph L v) {i j} (h : G.Reachable i j) :
    i = j ∨ (oneSiteGraph L v).Adj i j := by
  rw [G.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail j l _ ha ih =>
    rcases ih with rfl | ih
    · exact Or.inr (hg ha)
    by_cases he : i = l
    · exact Or.inl he
    · exact Or.inr (local_trans hv hp ih (hg ha) he)

private noncomputable def cell {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    Finset V := by classical exact univ.filter (G.Reachable i)

@[simp] private lemma mem_cell {V : Type*} [Fintype V] {G : SimpleGraph V} {i j} :
    j ∈ cell G i ↔ G.Reachable i j := by classical simp [cell]

private lemma cell_card {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    (cell G i).card = Nat.card {j // G.Reachable i j} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma distant_pairs {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {t : Fin k} (big : 4 < (L.rows t).card) {i j a b : Fin (2*n)}
    (hi : i ∈ L.rows t) (ij : L.block i = L.block j) (ab : L.block a = L.block b)
    (hij : i ≠ j) (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) :
    delta L v i j ≠ delta L v a b := by
  have small : ({i,j,a,b} : Finset _).card ≤ 4 := by
    calc
      _ ≤ (insert j {a,b} : Finset _).card + 1 := card_insert_le _ _
      _ ≤ (({a,b} : Finset _).card + 1) + 1 := by gcongr; exact card_insert_le _ _
      _ ≤ 4 := by have := card_le_two (a := a) (b := b); omega
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt big)
  have hz' := (mem_rows L t z).mp hz
  have iz := ((mem_rows L t i).mp hi).trans hz'.symm
  simp only [mem_insert, mem_singleton, not_or] at hout
  intro e
  have test := congrArg (pairing (delta L v i z)) e
  simp [delta_pair hv hp iz ij hij, delta_pair hv hp iz ab hab, hia, hib,
    hout.1, hout.2.1, hout.2.2.1, hout.2.2.2] at test

private lemma distinct_sites {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {t : Fin k} (big : 4 < (L.rows t).card) {i j a b} (hi : i ∈ L.rows t)
    (ij : (oneSiteGraph L v).Adj i j) (ab : (oneSiteGraph L v).Adj a b)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) {q r}
    (hq : AtSite (delta L v i j) q) (hr : AtSite (delta L v a b) r) : q ≠ r := by
  rintro rfl
  apply distant_pairs hv hp big hi ij.2.1 ab.2.1 ij.1 ab.1 hia hib
  apply equal_of_commuting hq hr
  simp [delta_pair hv hp ij.2.1 ab.2.1 ab.1, hia, hib, hja, hjb]

private lemma reachable_block {n k} {L : Layout n k} {G : InteractionGraph n}
    (hb : PreservesBlocks L G) {i j} (hr : G.Reachable i j) : L.block i = L.block j := by
  rw [G.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (hb _ _ ha)

private lemma cell_bound {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {G : InteractionGraph n} (hg : G ≤ oneSiteGraph L v) {t : Fin k} (big : 4 < (L.rows t).card)
    {x} (hx : x ∈ L.rows t) : (cell G x).card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨i,hi,j,hj,a,ha,b,hb,hij,hia,hib,hja,hjb,hab⟩ := three_lt_card.mp h
  have edge {u w} (hu : u ∈ cell G x) (hw : w ∈ cell G x) (hne : u ≠ w) :=
    (reach_local hv hp hg ((mem_cell.mp hu).symm.trans (mem_cell.mp hw))).resolve_left hne
  have e₁ := edge hi hj hij
  have e₂ := edge hj ha hja
  have e₃ := edge ha hb hab
  obtain ⟨q,hq⟩ := (weight_one L v e₁.1).mp e₁.2.2
  obtain ⟨r,hr⟩ := (weight_one L v e₂.1).mp e₂.2.2
  obtain ⟨s,hs⟩ := (weight_one L v e₃.1).mp e₃.2.2
  have hit : i ∈ L.rows t := (mem_rows L _ _).mpr
    ((reachable_block (L := L) (fun _ _ e => (hg e).2.1) (mem_cell.mp hi)).symm.trans
      ((mem_rows L _ _).mp hx))
  exact distinct_sites hv hp big hit e₁ e₃ hia hib hja hjb hq hs
    ((same_site hq hr (touch hv hp e₁ e₂ hia)).trans (same_site hr hs (touch hv hp e₂ e₃ hjb)))

/-- On the site of one matched edge all other matched pairs cancel. The two
remaining letters contradict the vanishing residual block parity. -/
private lemma no_matching {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {G : InteractionGraph n} (hg : G ≤ oneSiteGraph L v) {t : Fin k} (big : 4 < (L.rows t).card) :
    ¬ IsPerfectMatchingOn L G t := by
  classical
  intro perfect
  obtain ⟨i,hi⟩ := card_pos.mp (hv t).1
  obtain ⟨j,he,hu⟩ := perfect i hi
  have ij := hg he
  have hj : j ∈ L.rows t := (mem_rows L _ _).mpr (ij.2.1.symm.trans ((mem_rows L _ _).mp hi))
  obtain ⟨q,hq⟩ := (weight_one L v ij.1).mp ij.2.2
  have hfree : q ∉ L.pins := by
    intro hm
    exact hq.1 (by simp [delta, observed, hm])
  let rest := L.rows t \ {i,j}
  have rest_mem {a} (ha : a ∈ rest) : a ∈ L.rows t ∧ a ≠ i ∧ a ≠ j := by
    simpa [rest] using ha
  let mate (a) (ha : a ∈ rest) := (perfect a (rest_mem ha).1).choose
  have paired (a) (ha) : G.Adj a (mate a ha) := (perfect a (rest_mem ha).1).choose_spec.1
  have closed (a) (ha) : mate a ha ∈ rest := by
    have am := hg (paired a ha)
    have mt : mate a ha ∈ L.rows t := (mem_rows L _ _).mpr
      (am.2.1.symm.trans ((mem_rows L _ _).mp (rest_mem ha).1))
    have mi : mate a ha ≠ i := by
      intro e
      exact (rest_mem ha).2.2 (hu a (e ▸ (paired a ha).symm))
    have mj : mate a ha ≠ j := by
      intro e
      exact (rest_mem ha).2.1 ((perfect j hj).unique (e ▸ (paired a ha).symm) he.symm)
    simp [rest, mt, mi, mj]
  have zeroRest : ∑ a ∈ rest, observed L v a q = 0 := by
    refine sum_involution mate ?_ ?_ closed ?_
    · intro a ha
      have am := hg (paired a ha)
      obtain ⟨r,hr⟩ := (weight_one L v am.1).mp am.2.2
      have hm := rest_mem (closed a ha)
      exact hr.2 q (distinct_sites hv hp big hi ij am (rest_mem ha).2.1.symm hm.2.1.symm
        (rest_mem ha).2.2.symm hm.2.2.symm hq hr)
    · exact fun a ha _ => (paired a ha).ne.symm
    · intro a ha
      exact (perfect _ (rest_mem (closed a ha)).1).unique (paired _ (closed a ha)) (paired a ha).symm
  have sub : ({i,j} : Finset _) ⊆ L.rows t := insert_subset hi (singleton_subset_iff.mpr hj)
  have full := congrArg (fun w => letters w q) (hp.2 t)
  rw [letters_parity, Finset.sum_apply, letters_zAt] at full
  have hqp : q ≠ L.pivot t := fun e => hfree ((mem_pins L _).mpr ⟨t,e.symm⟩)
  have total : ∑ a ∈ L.rows t, observed L v a q = 0 := by
    simpa only [observed, ite_eq_right hfree, pin, ite_eq_right hqp] using full
  rw [← sum_sdiff sub, sum_pair ij.1] at total
  apply hq.1
  change observed L v i q + observed L v j q = 0
  simpa only [show ∑ a ∈ L.rows t \ {i,j}, observed L v a q = 0 from zeroRest,
    zero_add] using total

private lemma necessary {n k} {L : Layout n k} (hv : L.Valid) {G : InteractionGraph n}
    (h : CanLocalize L G) : PreservesBlocks L G ∧ ∀ b, BlockCriterion L G b := by
  obtain ⟨v,hp,hg⟩ := h
  refine ⟨fun _ _ e => (hg e).2.1, fun b => ?_⟩
  unfold BlockCriterion
  dsimp only
  split_ifs with h₂ h₄
  · intro i hi j he
    have e := hg he
    have hj : j ∈ L.rows b := (mem_rows L _ _).mpr (e.2.1.symm.trans ((mem_rows L _ _).mp hi))
    have eqp : ({i,j} : Finset _) = L.rows b := eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
      (by simp [e.1, h₂])
    have z := e.2.2
    rw [pairWeight, eqp, hp.2] at z
    have r : L.residualSites (zAt (L.pivot b)) = ∅ := by
      ext q
      simp [Layout.residualSites, TaperedMajoranaWeight.support, zAt, mem_pins]
      grind
    simp [r] at z
  · have ⟨hpos,he⟩ := hv b
    have big : 4 < (L.rows b).card := by omega
    exact ⟨fun i hi => cell_card G i ▸ cell_bound hv hp hg big hi, no_matching hv hp hg big⟩

/-- Nontrivial requested components. Singleton vertices are implicit. -/
private structure Packing {I : Type} [DecidableEq I] (A : Finset I)
    (parts : Finset (Finset I)) : Prop where
  contained : ∀ P ∈ parts, P ⊆ A
  sizes : ∀ P ∈ parts, P.card = 2 ∨ P.card = 3
  separate : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q
  spare : (∃ P ∈ parts, P.card = 3) ∨ ∃ i ∈ A, ∀ P ∈ parts, i ∉ P

/-- Contract a whole triple, a requested pair and a free vertex, or three free vertices. -/
private lemma choose_three {I : Type} [DecidableEq I] {A : Finset I} {parts : Finset (Finset I)}
    (pack : Packing A parts) (ha : 3 ≤ A.card) :
    ∃ K ⊆ A, K.card = 3 ∧ ∀ P ∈ parts, Disjoint P K ∨ P ⊆ K := by
  classical
  by_cases trip : ∃ P ∈ parts, P.card = 3
  · obtain ⟨K,hK,hsize⟩ := trip
    refine ⟨K,pack.contained _ hK,hsize,fun P hP => ?_⟩
    by_cases eq : P = K
    · exact Or.inr eq.subset
    · exact Or.inl (pack.separate _ hP _ hK eq)
  obtain ⟨i,hi,hfree⟩ := pack.spare.resolve_left trip
  rcases parts.eq_empty_or_nonempty with rfl | ⟨K,hK⟩
  · obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq ha
    exact ⟨S,hS,hcard,by simp⟩
  · have sz := (pack.sizes _ hK).resolve_right (fun e => trip ⟨_,hK,e⟩)
    refine ⟨insert i K, insert_subset hi (pack.contained _ hK), by simp [hfree _ hK, sz], ?_⟩
    intro P hP
    by_cases eq : P = K
    · exact Or.inr (eq ▸ subset_insert _ _)
    · exact Or.inl (by simpa [Finset.disjoint_insert_right, hfree _ hP] using (pack.separate _ hP _ hK eq))

private noncomputable def indexOn {I : Type} [DecidableEq I] {m : ℕ} {A : Finset I}
    (e : A ≃ Fin (m+1)) (i : I) : Fin (m+1) := if h : i ∈ A then e ⟨i,h⟩ else 0

private lemma index_ne {I : Type} [DecidableEq I] {m : ℕ} {A : Finset I}
    (e : A ≃ Fin (m+1)) {i j} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    indexOn e i ≠ indexOn e j := by
  simpa [indexOn,hi,hj] using hij

private lemma sum_indices {I M : Type} [DecidableEq I] [AddCommMonoid M] {m : ℕ} {A : Finset I}
    (e : A ≃ Fin (m+1)) (f : Fin (m+1) → M) :
    ∑ i ∈ A, f (indexOn e i) = ∑ j, f j := by
  rw [← sum_coe_sort]
  simpa [indexOn] using e.sum_comp f

private structure BlockFrame {I C : Type} [Fintype C] [DecidableEq C] (A : Finset I)
    (s : Finset C) (p : C) (base : Word C) (w : I → Word C) : Prop where
  frame : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → pairing (w i) (w j) = 1
  total : ∑ i ∈ A, w i = pin p
  pivot : ∀ i ∈ A, (w i p).1 = 1
  outside : ∀ i ∈ A, ∀ q, q ∉ s → q ≠ p → w i q = base q

private def Covers {I C : Type} [DecidableEq I] (t : Finset C) (w : I → Word C)
    (parts : Finset (Finset I)) : Prop :=
  ∀ P ∈ parts, ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (differences t (w i) (w j)).card = 1

/-- Ternary expansion preserves every request in an untouched part. Its three new
leaves differ at exactly their fresh site. -/
private lemma build_packing {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C]
    (p : C) (base : Word C) (t : Finset C) (hp : p ∉ t) (hb : ∀ q ∈ t, base q = 0)
    (s : Finset C) (hst : s ⊆ t) (A : Finset I) (parts : Finset (Finset I))
    (size : A.card = 2*(s.card+1)) (pack : Packing A parts) :
    ∃ w, BlockFrame A s p base w ∧ Covers t w parts := by
  classical
  induction s using Finset.induction_on generalizing A parts with
  | empty =>
    have two : A.card = 2 := by simpa using size
    let e : A ≃ Fin 2 := Fintype.equivOfCardEq (by simp [two])
    let f (j : Fin 2) := Function.update base p (rootLetter j)
    have root := block_roots p base t hp hb
    refine ⟨fun i => f (indexOn e i), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact fun _ hi _ hj hij => root.frame _ _ (index_ne e hi hj hij)
    · exact (sum_indices e f).trans root.parity_sum
    · exact fun _ _ => root.pivot _
    · exact fun _ _ => root.outside _
    · intro P hP
      have cardle := card_le_card (pack.contained P hP)
      have cardeq : P.card = 2 := by have := pack.sizes P hP; omega
      have eq := eq_of_subset_of_card_le (pack.contained P hP) (by omega)
      rcases pack.spare with ⟨Q,hQ,sz⟩ | ⟨i,hi,hfree⟩
      · have := card_le_card (pack.contained Q hQ); omega
      · exact False.elim (hfree P hP (eq ▸ hi))
  | @insert q s hqs ih =>
    have hqt := hst (mem_insert_self q s)
    have hqp : q ≠ p := fun e => hp (e ▸ hqt)
    have size' : A.card = 2*(s.card+2) := by simpa [card_insert_of_notMem hqs, Nat.add_assoc] using size
    obtain ⟨K,hK,h3,hparts⟩ := choose_three pack (by omega)
    obtain ⟨parent,hpar⟩ := card_pos.mp (show 0 < K.card by omega)
    let R := A \ K
    let B := insert parent R
    let kept := parts.filter (fun P => Disjoint P K)
    have pr : parent ∉ R := fun h => (mem_sdiff.mp h).2 hpar
    have sizeB : B.card = 2*(s.card+1) := by
      have := card_sdiff_add_card_eq_card hK
      simp only [B, card_insert_of_notMem pr, R]
      omega
    have subB : R ⊆ B := subset_insert _ _
    have pk : Packing B kept := by
      refine ⟨?_, fun P hP => pack.sizes P (mem_filter.mp hP).1, ?_, Or.inr ⟨parent,
        mem_insert_self _ _, ?_⟩⟩
      · intro P hP i hi
        obtain ⟨hm,hd⟩ := mem_filter.mp hP
        exact subB (mem_sdiff.mpr ⟨pack.contained P hm hi, disjoint_left.mp hd hi⟩)
      · exact fun P hP Q hQ => pack.separate P (mem_filter.mp hP).1 Q (mem_filter.mp hQ).1
      · exact fun P hP hi => disjoint_left.mp (mem_filter.mp hP).2 hi hpar
    obtain ⟨w,hw,hcover⟩ := ih (fun _ h => hst (mem_insert_of_mem h)) B kept sizeB pk
    let e : K ≃ Fin 3 := Fintype.equivOfCardEq (by simp [h3])
    let child (j : Fin 3) := Function.update (w parent) q (axis j)
    let w' (i : I) := if i ∈ K then child (indexOn e i) else w i
    have fresh (i) (hi : i ∈ B) : w i q = 0 := (hw.outside i hi q hqs hqp).trans (hb q hqt)
    have parentB : parent ∈ B := mem_insert_self _ _
    have restB {i} (ha : i ∈ A) (hn : i ∉ K) : i ∈ B := subB (mem_sdiff.mpr ⟨ha,hn⟩)
    have mix {i} (ha : i ∈ A) (hn : i ∉ K) (j : Fin 3) : pairing (w i) (child j) = 1 := by
      dsimp only [child]
      rw [pairing_fresh _ _ _ _ (fresh i (restB ha hn))]
      exact hw.frame _ (restB ha hn) _ parentB (fun e => hn (e ▸ hpar))
    refine ⟨w', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi j hj hij
      by_cases ik : i ∈ K <;> by_cases jk : j ∈ K <;> simp only [w', ik, jk, ite_true, ite_false]
      · dsimp only [child]
        rw [pairing_siblings]
        exact (by decide : ∀ a b : Fin 3, a ≠ b → localPair (axis a) (axis b) = 1)
          _ _ (index_ne e ik jk hij)
      · rw [pairing_comm]; exact mix hj jk _
      · exact mix hi ik _
      · exact hw.frame i (restB hi ik) j (restB hj jk) hij
    · have sumK : ∑ i ∈ K, w' i = w parent := by
        calc
          _ = ∑ i ∈ K, child (indexOn e i) := sum_congr rfl (fun i hi => ite_eq_left hi)
          _ = ∑ j, child j := sum_indices e child
          _ = w parent := by
            funext c
            rw [Fin.sum_univ_three]
            simp only [Pi.add_apply]
            by_cases hc : c = q
            · subst c
              simp only [child, Function.update_self, fresh _ parentB]
              exact (by decide : axis 0 + axis 1 + axis 2 = 0)
            · simp only [child, Function.update_of_ne hc]
              exact (by decide : ∀ x : Letter, x+x+x=x) _
      have sumR : ∑ i ∈ R, w' i = ∑ i ∈ R, w i := sum_congr rfl (fun i hi => ite_eq_right (mem_sdiff.mp hi).2)
      rw [← sum_sdiff hK, sumK, sumR, add_comm, ← sum_insert pr]
      exact hw.total
    · intro i hi
      by_cases ik : i ∈ K
      · simpa [w', ik, child, Function.update_of_ne hqp.symm] using hw.pivot _ parentB
      · simpa [w', ik] using hw.pivot _ (restB hi ik)
    · intro i hi c hc hcp
      obtain ⟨hcq,hcs⟩ : c ≠ q ∧ c ∉ s := by simpa using hc
      by_cases ik : i ∈ K
      · simpa [w',ik,child,Function.update_of_ne hcq] using hw.outside _ parentB c hcs hcp
      · simpa [w',ik] using hw.outside _ (restB hi ik) c hcs hcp
    · intro P hP i hi j hj hij
      rcases hparts P hP with dis | sub
      · simpa only [w', ite_eq_right (disjoint_left.mp dis hi), ite_eq_right (disjoint_left.mp dis hj)] using
          hcover P (mem_filter.mpr ⟨hP,dis⟩) i hi j hj hij
      · have ik := sub hi
        have jk := sub hj
        have axes : axis (indexOn e i) ≠ axis (indexOn e j) :=
          (by decide : Function.Injective axis).ne (index_ne e ik jk hij)
        suffices differences t (w' i) (w' j) = {q} by simp [this]
        ext c
        by_cases hc : c = q
        · subst c; simp [w',ik,jk,differences,child,hqt,axes]
        · simp [w',ik,jk,differences,child,hc]

private lemma weight_pos {n k} {L : Layout n k} (hv : L.Valid) {v : Family n} (hp : L.Pinned v)
    {t} (ht : 2 < (L.rows t).card) {i j : Fin (2*n)} (hi : i ∈ L.rows t)
    (hb : L.block i = L.block j) (hne : i ≠ j) : 0 < pairWeight L v i j := by
  classical
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card ((card_le_two (a := i) (b := j)).trans_lt ht)
  have iz := ((mem_rows L _ _).mp hi).trans ((mem_rows L _ _).mp hz).symm
  simp only [mem_insert, mem_singleton, not_or] at hout
  have nonzero : pairing (delta L v i z) (delta L v i j) = 1 := by
    simp [delta_pair hv hp iz hb hne,hout.1,hout.2]
  rw [weight_eq L v hne, card_pos]
  by_contra hempty
  have zero (q) : delta L v i j q = 0 := by
    by_cases h : q ∈ L.pins
    · simp [delta,observed,h]
    · apply (letters_cancel _ _).mpr
      simp only [observed,ite_eq_right h]
      exact Classical.byContradiction (fun hn => hempty ⟨q,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,hn⟩⟩)
  simp [pairing,zero] at nonzero

/-- Assemble independent block frames. Tags on earlier pivots give cross-block
anticommutation, while the differences within each block cancel those tags. -/
private lemma realize_groups {n k} (L : Layout n k) (hv : L.Valid) (G : InteractionGraph n)
    (hb : PreservesBlocks L G) (groups : ∀ b, ∃ parts, Packing (L.rows b) parts ∧
      ∀ i ∈ L.rows b, ∀ j, G.Adj i j →
        (L.rows b).card = 4 ∨ ∃ P ∈ parts, i ∈ P ∧ j ∈ P) : CanLocalize L G := by
  classical
  let t := univ \ L.pins
  have unpinned (a) : L.pivot a ∉ t := by simp [t]
  obtain ⟨s,hs,counts,sep⟩ := allocate L hv
  choose parts pack cover using groups
  choose W H C using fun b => build_packing (L.pivot b) (tagWord L b) t (unpinned b)
    (tag_spectator L b) (s b) (hs b) (L.rows b) (parts b) (counts b) (pack b)
  let whole (i : Fin (2*n)) := W (L.block i) i
  have restrict (b i) (hi : i ∈ L.rows b) : whole i = W b i := by
    simp only [whole, (mem_rows L b i).mp hi]
  have foreign (b i) (hi : i ∈ L.rows b) (a) (hab : a ≠ b) :
      W b i (L.pivot a) = if a < b then Z else 0 := by
    rw [(H b).outside i hi _ (fun h => unpinned a (hs b h)) (L.pivot.injective.ne hab), tag_pivot]
  have off (b i) (hi : i ∈ L.rows b) (q) (hqt : q ∈ t) (hq : q ∉ s b) : W b i q = 0 :=
    ((H b).outside i hi q hq (fun e => unpinned b (e ▸ hqt))).trans (tag_spectator L b q hqt)
  have cross (b c) (hbc : b < c) (i) (hi : i ∈ L.rows b) (j) (hj : j ∈ L.rows c) :
      pairing (W b i) (W c j) = 1 := by
    unfold pairing
    rw [sum_eq_single (L.pivot b)]
    · simp [foreign c j hj b hbc.ne, hbc, localPair, Z, (H b).pivot i hi]
    · intro q _ hq
      by_cases hpin : q ∈ L.pins
      · obtain ⟨a, rfl⟩ := (mem_pins L q).mp hpin
        have hab : a ≠ b := fun h => hq (congrArg L.pivot h)
        by_cases hac : a = c
        · subst a
          simp [foreign b i hi c hab, not_lt_of_ge hbc.le]
        · simp only [foreign b i hi a hab, foreign c j hj a hac]
          split_ifs <;> simp
      · have ht : q ∈ t := mem_sdiff.mpr ⟨mem_univ _,hpin⟩
        by_cases hqb : q ∈ s b
        · rw [off c j hj q ht (disjoint_left.mp (sep b c hbc.ne) hqb),localPair_zero]
        · rw [off b i hi q ht hqb,zero_localPair]
    · simp
  let v : Family n := fun i => toPauli (whole i)
  have own (i) : i ∈ L.rows (L.block i) := (mem_rows L _ _).mpr rfl
  have pinOk : L.Pinned v := by
    constructor
    · apply (frame_iff v).mpr
      intro i j hij
      simp only [v,letters_toPauli]
      rcases lt_trichotomy (L.block i) (L.block j) with h | h | h
      · exact cross _ _ h _ (own i) _ (own j)
      · have hj := (mem_rows L (L.block i) j).mpr h.symm
        rw [restrict _ j hj]
        exact (H _).frame _ (own i) _ hj hij
      · rw [pairing_comm]
        exact cross _ _ h _ (own j) _ (own i)
    · intro b
      apply letters_injective
      simp only [letters_parity,v,letters_toPauli,letters_zAt]
      exact (sum_congr rfl (fun i hi => restrict b i hi)).trans (H b).total
  refine ⟨v,pinOk,?_⟩
  intro i j hij
  have bij := hb i j hij
  let b := L.block i
  have hi : i ∈ L.rows b := own i
  have hj : j ∈ L.rows b := (mem_rows L _ _).mpr bij.symm
  have wt : pairWeight L v i j = (differences t (W b i) (W b j)).card := by
    rw [weight_eq L v hij.ne]
    simp only [v,letters_toPauli,restrict b i hi,restrict b j hj,t]
  refine ⟨hij.ne,bij,?_⟩
  rcases cover b i hi j hij with four | ⟨P,hP,iP,jP⟩
  · have pos := weight_pos hv pinOk (t := b) (by omega) hi bij hij.ne
    have sub : differences t (W b i) (W b j) ⊆ s b := by
      intro q hq
      obtain ⟨qt,neq⟩ := mem_filter.mp hq
      exact Classical.byContradiction fun hn => neq ((off b i hi q qt hn).trans (off b j hj q qt hn).symm)
    have cnt := counts b
    have le := card_le_card sub
    omega
  · exact wt.trans (C b P hP i iP j jP hij.ne)

private lemma cell_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {i j} (h : G.Reachable i j) :
    cell G i = cell G j := by
  ext x
  exact mem_cell.trans ((show G.Reachable i x ↔ G.Reachable j x from
    ⟨fun e => h.symm.trans e,fun e => h.trans e⟩).trans mem_cell.symm)

private lemma own_cell {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) : i ∈ cell G i :=
  mem_cell.mpr Reachable.rfl

private lemma degree_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) : G.degree i ≤ (cell G i).card - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem (own_cell G i)]
  apply card_le_card
  intro j hj
  have e := (G.mem_neighborFinset i j).mp hj
  exact mem_erase.mpr ⟨e.ne.symm,mem_cell.mpr e.reachable⟩

private lemma unique_of_cell_two {V : Type*} [Fintype V] (G : SimpleGraph V) {i}
    (h : (cell G i).card = 2) : ∃! j, G.Adj i j := by
  classical
  obtain ⟨j,hj,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset _).card < (cell G i).card by simp [h])
  have pos := (G.degree_pos_iff_mem_support i).mpr (mem_support_of_reachable
    (fun e => hne (mem_singleton.mpr e.symm)) (mem_cell.mp hj))
  have le := degree_bound G i
  exact degree_eq_one_iff_existsUnique_adj.mp (by omega)

private lemma sufficient {n k} {L : Layout n k} (hv : L.Valid) {G : InteractionGraph n}
    (hb : PreservesBlocks L G) (crit : ∀ b, BlockCriterion L G b) : CanLocalize L G := by
  classical
  apply realize_groups L hv G hb
  intro b
  have criterion := crit b
  by_cases small : (L.rows b).card = 2 ∨ (L.rows b).card = 4
  · obtain ⟨i,hi⟩ := card_pos.mp (hv b).1
    refine ⟨∅,⟨by simp,by simp,by simp,Or.inr ⟨i,hi,by simp⟩⟩,?_⟩
    intro j hj l he
    rcases small with two | four
    · exact False.elim ((by simpa [BlockCriterion,two] using criterion : ∀ x ∈ L.rows b, ∀ y, ¬G.Adj x y) j hj l he)
    · exact Or.inl four
  obtain ⟨two,four⟩ := not_or.mp small
  simp only [BlockCriterion,two,four,ite_false] at criterion
  let parts := ((L.rows b).image (cell G)).filter (fun P => 2 ≤ P.card)
  have block {i} (hi : i ∈ L.rows b) : cell G i ⊆ L.rows b := fun j hj =>
    (mem_rows L _ _).mpr ((reachable_block hb (mem_cell.mp hj)).symm.trans ((mem_rows L _ _).mp hi))
  have repr {P} (hP : P ∈ parts) : (∃ i ∈ L.rows b, cell G i = P) ∧ 2 ≤ P.card :=
    ⟨mem_image.mp (mem_filter.mp hP).1,(mem_filter.mp hP).2⟩
  have packed {i} (hi : i ∈ L.rows b) (sz : 2 ≤ (cell G i).card) : cell G i ∈ parts :=
    mem_filter.mpr ⟨mem_image_of_mem _ hi,sz⟩
  refine ⟨parts,⟨?_,?_,?_,?_⟩,?_⟩
  · intro P hP
    obtain ⟨⟨i,hi,rfl⟩,_⟩ := repr hP
    exact block hi
  · intro P hP
    obtain ⟨⟨i,hi,rfl⟩,lo⟩ := repr hP
    have up := cell_card G i ▸ criterion.1 i hi
    omega
  · intro P hP Q hQ hn
    obtain ⟨⟨i,_,rfl⟩,_⟩ := repr hP
    obtain ⟨⟨j,_,rfl⟩,_⟩ := repr hQ
    exact disjoint_left.mpr (fun x hx hy => hn (cell_eq ((mem_cell.mp hx).trans (mem_cell.mp hy).symm)))
  · by_contra! bad
    apply criterion.2
    intro i hi
    apply unique_of_cell_two
    have up : (cell G i).card ≤ 3 := (cell_card G i).symm ▸ criterion.1 i hi
    obtain ⟨P,hP,im⟩ := bad.2 i hi
    obtain ⟨⟨j,hj,rfl⟩,lo⟩ := repr hP
    rw [cell_eq (mem_cell.mp im)] at lo hP
    have := bad.1 _ hP
    omega
  · intro i hi j e
    have one := own_cell G i
    have other := mem_cell.mpr e.reachable
    exact Or.inr ⟨cell G i,packed hi (one_lt_card.mpr ⟨i,one,j,other,e.ne⟩),one,other⟩

/-- The edge count for as many disjoint triples as fit, with one possible leftover pair. -/
private def packedCount (N : ℕ) := 3 * (N / 3) + (N % 3) / 2

private lemma add_small_count (m a : ℕ) (ha : a ≤ 3) :
    2 * packedCount m + a * (a-1) ≤ 2 * packedCount (m+a) := by
  interval_cases a <;> unfold packedCount <;> omega

private lemma sum_blocks {n k} (L : Layout n k) (f : Fin (2*n) → ℕ) :
    (∑ b, ∑ i ∈ L.rows b, f i) = ∑ i, f i :=
  sum_fiberwise_of_maps_to (fun i _ => mem_univ (L.block i)) _

private lemma degree_sum {n} (G : InteractionGraph n) [DecidableRel G.Adj] :
    ∑ i, G.degree i = 2 * edgeCount G := by
  rw [edgeCount, Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact G.sum_degrees_eq_twice_card_edges

/-- Remove one component at a time and charge at most twice its number of edges
against the optimal packing of triples and a possible pair. -/
private lemma small_components_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (closed : ∀ i ∈ A, cell G i ⊆ A)
    (small : ∀ i ∈ A, (cell G i).card ≤ 3) :
    ∑ i ∈ A, G.degree i ≤ 2 * packedCount A.card := by
  classical
  induction A using Finset.strongInduction with | H A ih => ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp [packedCount]
  let K := cell G i
  have sub : K ⊆ A := closed i hi
  have ik : i ∈ K := own_cell G i
  have rest : A \ K ⊂ A := ssubset_iff.mpr ⟨i,by simp [ik, insert_subset_iff, hi]⟩
  have recBound := ih _ rest (fun j hj l hl => mem_sdiff.mpr ⟨closed j (sdiff_subset hj) hl, by
    intro hk
    exact (mem_sdiff.mp hj).2 (mem_cell.mpr ((mem_cell.mp hk).trans (mem_cell.mp hl).symm))⟩)
    (fun j hj => small j (sdiff_subset hj))
  have cost : ∑ j ∈ K, G.degree j ≤ K.card * (K.card-1) := by
    calc
      _ ≤ ∑ _j ∈ K, (K.card-1) := sum_le_sum (fun j hj =>
        (degree_bound G j).trans_eq (by rw [← cell_eq (mem_cell.mp hj)]))
      _ = _ := by simp
  have sz := card_sdiff_add_card_eq_card sub
  rw [← sum_sdiff sub (f := fun i => G.degree i)]
  exact (Nat.add_le_add recBound cost).trans ((add_small_count _ _ (small i hi)).trans_eq (by rw [sz]))

private lemma maximum_bound {n k} (L : Layout n k) (hv : L.Valid) (G : InteractionGraph n)
    (h : CanLocalize L G) : edgeCount G ≤ ∑ b, blockMaximum (L.rows b).card := by
  classical
  obtain ⟨hb,crit⟩ := necessary hv h
  have bound (b) : ∑ i ∈ L.rows b, G.degree i ≤ 2 * blockMaximum (L.rows b).card := by
    have hc := crit b
    have closed (i) (hi : i ∈ L.rows b) : cell G i ⊆ L.rows b := fun j hj =>
      (mem_rows L _ _).mpr ((reachable_block hb (mem_cell.mp hj)).symm.trans ((mem_rows L _ _).mp hi))
    by_cases two : (L.rows b).card = 2
    · have empty : ∀ i ∈ L.rows b, ∀ j, ¬ G.Adj i j := by simpa [BlockCriterion,two] using hc
      have zero : ∀ i ∈ L.rows b, G.degree i = 0 := fun i hi =>
        (G.degree_eq_zero i).mpr (fun j => empty i hi j)
      simp [sum_eq_zero zero,blockMaximum,two]
    by_cases four : (L.rows b).card = 4
    · calc
        _ ≤ ∑ _i ∈ L.rows b, 3 := sum_le_sum (fun i hi => (degree_bound G i).trans (by
          have := card_le_card (closed i hi); omega))
        _ = _ := by simp [blockMaximum,four]
    · simp only [BlockCriterion,two,four,ite_false] at hc
      simpa only [blockMaximum,two,four,ite_false,packedCount] using
        small_components_bound G (L.rows b) closed (fun i hi => (cell_card G i).symm ▸ hc.1 i hi)
  have hd := sum_le_sum (s := univ) (fun b _ => bound b)
  rw [sum_blocks, degree_sum, ← mul_sum] at hd
  omega

/-- A partition specified by the part containing each vertex. -/
private structure PartitionOn {V : Type} (A : Finset V) (part : V → Finset V) : Prop where
  own : ∀ i ∈ A, i ∈ part i
  sub : ∀ i ∈ A, part i ⊆ A
  agree : ∀ i ∈ A, ∀ j ∈ part i, part j = part i

private lemma partition_triples {V : Type} [DecidableEq V] (A : Finset V) :
    ∃ part : V → Finset V, PartitionOn A part ∧ (∀ i ∈ A, (part i).card ≤ 3) ∧
      (∑ i ∈ A, ((part i).card - 1)) = 2 * packedCount A.card ∧
      (3 ≤ A.card → ∃ i ∈ A, (part i).card = 3) := by
  classical
  induction A using Finset.strongInduction with | H A ih => ?_
  by_cases big : 3 ≤ A.card
  · obtain ⟨K,sub,h3⟩ := exists_subset_card_eq big
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by omega)
    have rest : A \ K ⊂ A := ssubset_iff.mpr ⟨i,by simp [hi, sub hi, insert_subset_iff]⟩
    obtain ⟨f,H,small,cost,_⟩ := ih _ rest
    let part (j) := if j ∈ K then K else f j
    have inRest {j} (hj : j ∈ A) (hn : j ∉ K) : j ∈ A \ K := mem_sdiff.mpr ⟨hj,hn⟩
    refine ⟨part,⟨?_,?_,?_⟩,?_,?_,fun _ => ⟨i,sub hi,by simp [part,hi,h3]⟩⟩
    · intro j hj
      by_cases h : j ∈ K
      · simp [part,h]
      · simpa [part,h] using H.own j (inRest hj h)
    · intro j hj
      by_cases h : j ∈ K
      · simpa [part,h] using sub
      · simpa [part,h] using (H.sub j (inRest hj h)).trans sdiff_subset
    · intro j hj l hl
      by_cases h : j ∈ K
      · have lk : l ∈ K := by simpa [part,h] using hl
        simp [part,h,lk]
      · have lf : l ∈ f j := by simpa [part,h] using hl
        have ln := (mem_sdiff.mp (H.sub j (inRest hj h) lf)).2
        simp [part,h,ln,H.agree j (inRest hj h) l lf]
    · intro j hj
      by_cases h : j ∈ K
      · simp [part,h,h3]
      · simpa [part,h] using small j (inRest hj h)
    · have costR : ∑ j ∈ A \ K, ((part j).card-1) = 2 * packedCount (A \ K).card :=
        (sum_congr rfl (fun j hj => by simp only [part,ite_eq_right (mem_sdiff.mp hj).2])).trans cost
      have costK : ∑ j ∈ K, ((part j).card-1) = 6 := by
        calc
          _ = ∑ _j ∈ K, 2 := sum_congr rfl (fun j hj => by simp [part,hj,h3])
          _ = 6 := by simp [h3]
      have sz := card_sdiff_add_card_eq_card sub
      rw [← sum_sdiff sub, costK, costR]
      unfold packedCount
      omega
  · refine ⟨fun _ => A,⟨fun _ h => h,fun _ _ => Subset.rfl,fun _ _ _ _ => rfl⟩,
      fun _ _ => (show A.card ≤ 3 by omega), ?_, fun h => (big h).elim⟩
    have le : A.card ≤ 2 := by omega
    simp only [sum_const,nsmul_eq_mul]
    interval_cases h : A.card <;> decide

private lemma block_parts {V : Type} [DecidableEq V] (A : Finset V) :
    ∃ part : V → Finset V, PartitionOn A part ∧
      (∑ i ∈ A, ((part i).card-1)) = 2 * blockMaximum A.card ∧
      (A.card = 2 → ∀ i ∈ A, part i = {i}) ∧
      (4 < A.card → (∀ i ∈ A, (part i).card ≤ 3) ∧ ∃ i ∈ A, (part i).card = 3) := by
  classical
  by_cases two : A.card = 2
  · refine ⟨fun i => {i},⟨by simp,fun i hi => singleton_subset_iff.mpr hi,?_⟩,?_,by simp,?_⟩
    · intro i _ j hj; simp_all
    · simp [blockMaximum,two]
    · omega
  by_cases four : A.card = 4
  · refine ⟨fun _ => A,⟨fun _ hi => hi,fun _ _ => Subset.rfl,fun _ _ _ _ => rfl⟩,?_,?_,?_⟩
    · simp [blockMaximum,four]
    · omega
    · omega
  obtain ⟨p,H,sm,cost,tri⟩ := partition_triples A
  exact ⟨p,H,by simpa [blockMaximum,two,four,packedCount] using cost,fun e => (two e).elim,
    fun h => ⟨sm,tri (by omega)⟩⟩

private def partGraph {V : Type} (part : V → Finset V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ part i = part j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma part_mem {V : Type} [Fintype V] {p : V → Finset V} (h : PartitionOn univ p)
    {i j} : j ∈ p i ↔ p i = p j :=
  ⟨fun hj => (h.agree i (mem_univ i) j hj).symm,fun e => e ▸ h.own j (mem_univ j)⟩

private lemma part_cell {V : Type} [Fintype V] {p : V → Finset V} (h : PartitionOn univ p)
    (i) : cell (partGraph p) i = p i := by
  ext j
  rw [mem_cell, part_mem h, reachable_iff_reflTransGen]
  constructor
  · intro path
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans edge.2
  · intro eq
    by_cases he : i = j
    · subst j; exact .refl
    · exact .single (show (partGraph p).Adj i j from ⟨he,eq⟩)

private lemma part_degree {V : Type} [Fintype V] [DecidableEq V] {p : V → Finset V}
    (h : PartitionOn univ p) [DecidableRel (partGraph p).Adj] (i) :
    (partGraph p).degree i = (p i).card-1 := by
  have neigh : (partGraph p).neighborFinset i = (p i).erase i := by
    ext j
    rw [mem_neighborFinset,mem_erase,part_mem h]
    exact and_congr_left' ne_comm
  rw [← card_neighborFinset_eq_degree,neigh,card_erase_of_mem (h.own i (mem_univ i))]

private lemma localize_partition {n k} {L : Layout n k} (hv : L.Valid)
    {p : Fin (2*n) → Finset (Fin (2*n))} (h : PartitionOn univ p)
    (blocks : ∀ i j, j ∈ p i → L.block i = L.block j)
    (pairs : ∀ b, (L.rows b).card = 2 → ∀ i ∈ L.rows b, p i = {i})
    (large : ∀ b, 4 < (L.rows b).card →
      (∀ i ∈ L.rows b, (p i).card ≤ 3) ∧ ∃ i ∈ L.rows b, (p i).card = 3) :
    CanLocalize L (partGraph p) := by
  classical
  apply sufficient (G := partGraph p) hv (fun i j e => blocks i j ((part_mem h).mpr e.2))
  intro b
  unfold BlockCriterion
  dsimp only
  split_ifs with two four
  · intro i hi j e
    have hj := (part_mem h).mpr e.2
    rw [pairs b two i hi,mem_singleton] at hj
    exact e.1 hj.symm
  · obtain ⟨pos,even⟩ := hv b
    obtain ⟨sm,⟨i,hi,tri⟩⟩ := large b (by omega)
    refine ⟨fun j hj => ?_,fun perfect => ?_⟩
    · rw [← cell_card,part_cell h]
      exact sm j hj
    · have deg := degree_eq_one_iff_existsUnique_adj.mpr (perfect i hi)
      rw [part_degree h,tri] at deg
      contradiction

private lemma count_mono {n} {G H : InteractionGraph n} (h : G ≤ H) : edgeCount G ≤ edgeCount H := by
  classical
  simp only [edgeCount, Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact card_le_card (edgeFinset_mono h)

private lemma greatest_count {n k} (L : Layout n k) (hv : L.Valid) :
    IsGreatest {c : ℕ | ∃ v : Family n, L.Pinned v ∧ edgeCount (oneSiteGraph L v) = c}
      (∑ b, blockMaximum (L.rows b).card) := by
  classical
  have upper (v : Family n) (hp : L.Pinned v) :=
    maximum_bound L hv (oneSiteGraph L v) ⟨v,hp,le_rfl⟩
  refine ⟨?_,?_⟩
  · choose f F cost pairs big using fun b => block_parts (L.rows b)
    let p (i : Fin (2*n)) := f (L.block i) i
    have own (i) : i ∈ L.rows (L.block i) := (mem_rows L _ _).mpr rfl
    have atBlock (b i) (hi : i ∈ L.rows b) : p i = f b i := by simp only [p,(mem_rows L _ _).mp hi]
    have inside (i j) (hj : j ∈ p i) : j ∈ L.rows (L.block i) := (F _).sub i (own i) hj
    have blocks (i j) (hj : j ∈ p i) : L.block i = L.block j := ((mem_rows L _ _).mp (inside i j hj)).symm
    have H : PartitionOn univ p :=
      ⟨fun i _ => (F _).own i (own i),fun _ _ => subset_univ _,
        fun i _ j hj => (atBlock _ j (inside i j hj)).trans ((F _).agree i (own i) j hj)⟩
    have smallRule (b) (two : (L.rows b).card = 2) (i) (hi : i ∈ L.rows b) : p i = {i} :=
      (atBlock _ _ hi).trans (pairs b two i hi)
    have bigRule (b) (hb : 4 < (L.rows b).card) :
        (∀ i ∈ L.rows b, (p i).card ≤ 3) ∧ ∃ i ∈ L.rows b, (p i).card = 3 := by
      obtain ⟨sm,⟨i,hi,tri⟩⟩ := big b hb
      exact ⟨fun j hj => atBlock b j hj ▸ sm j hj,⟨i,hi,atBlock b i hi ▸ tri⟩⟩
    obtain ⟨v,hp,hg⟩ := localize_partition hv H blocks smallRule bigRule
    have byBlock (b) : ∑ i ∈ L.rows b, (partGraph p).degree i = 2 * blockMaximum (L.rows b).card := by
      exact (sum_congr rfl (fun i hi => (part_degree H i).trans (by rw [atBlock b i hi]))).trans (cost b)
    have hd := sum_congr (s₁ := univ) rfl (fun b _ => byBlock b)
    rw [sum_blocks,degree_sum,← mul_sum] at hd
    have bound := count_mono hg
    exact ⟨v,hp,le_antisymm (upper v hp) (by omega)⟩
  · rintro c ⟨v,hp,rfl⟩
    exact upper v hp

/-- At the threshold every vertex has degree two. Its component has at most
three vertices, so its two neighbors complete a triangle. -/
private lemma factor_of_count {n} {G H : InteractionGraph n} (sub : H ≤ G)
    (small : ∀ i, (cell H i).card ≤ 3) (threshold : 2*n ≤ edgeCount H) : HasTriangleFactor G := by
  classical
  have le (i) : H.degree i ≤ 2 := (degree_bound H i).trans (by have := small i; omega)
  have two (i) : H.degree i = 2 := by
    by_contra ne
    have strict : (∑ j, H.degree j) < ∑ _j : Fin (2*n), 2 :=
      sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,lt_of_le_of_ne (le i) ne⟩
    rw [degree_sum] at strict
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at strict
    omega
  have three (i) : (cell H i).card = 3 := by
    have bound := degree_bound H i
    rw [two] at bound
    have := small i
    omega
  have neigh (a) : H.neighborFinset a = (cell H a).erase a := by
    apply eq_of_subset_of_card_le
    · intro j hj
      have e := (H.mem_neighborFinset a j).mp hj
      exact mem_erase.mpr ⟨e.ne.symm,mem_cell.mpr e.reachable⟩
    · simp [card_erase_of_mem (own_cell H a),three,two]
  refine ⟨univ.image (cell H),?_,?_⟩
  · intro P hP
    obtain ⟨i,_,rfl⟩ := mem_image.mp hP
    refine ⟨?_,three i⟩
    intro a ha b hb hab
    apply sub
    apply (H.mem_neighborFinset a b).mp
    rw [neigh, ← cell_eq (mem_cell.mp (show a ∈ cell H i from ha))]
    exact mem_erase.mpr ⟨hab.symm,hb⟩
  · intro i
    refine ⟨cell H i,⟨mem_image_of_mem _ (mem_univ _),own_cell H i⟩,?_⟩
    rintro P ⟨hP,hi⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hP
    exact cell_eq (mem_cell.mp hi)

private lemma factor_threshold {n k} (L : Layout n k) (hv : L.Valid)
    (six : ∀ b, 6 ∣ (L.rows b).card) (G : InteractionGraph n) (hb : PreservesBlocks L G) :
    (∃ v : Family n, L.Pinned v ∧ 2*n ≤ edgeCount (G ⊓ oneSiteGraph L v)) ↔ HasTriangleFactor G := by
  classical
  have big (b) : 4 < (L.rows b).card := by
    have := Nat.le_of_dvd (hv b).1 (six b)
    omega
  constructor
  · rintro ⟨v,hp,count⟩
    exact factor_of_count inf_le_left (fun i => cell_bound hv hp inf_le_right
      (big (L.block i)) ((mem_rows L _ _).mpr rfl)) count
  · rintro ⟨parts,clique,cover⟩
    let p (i : Fin (2*n)) := (cover i).choose
    have prop (i) : p i ∈ parts ∧ i ∈ p i := (cover i).choose_spec.1
    have H : PartitionOn univ p := ⟨fun i _ => (prop i).2,fun _ _ => subset_univ _,
      fun i _ j hj => (cover j).unique (prop j) ⟨(prop i).1,hj⟩⟩
    have sub : partGraph p ≤ G := by
      intro i j e
      exact (clique _ (prop i).1).isClique (prop i).2 ((part_mem H).mpr e.2) e.1
    have blocks (i j) (hj : j ∈ p i) : L.block i = L.block j := by
      by_cases e : i = j
      · rw [e]
      · exact hb _ _ (sub ⟨e,(part_mem H).mp hj⟩)
    have sz (i) : (p i).card = 3 := (clique _ (prop i).1).card_eq
    obtain ⟨v,hp,hg⟩ := localize_partition hv H blocks (fun b eq => by have := big b; omega)
      (fun b _ => by
        obtain ⟨i,hi⟩ := card_pos.mp (hv b).1
        exact ⟨fun j _ => (sz j).le,⟨i,hi,sz i⟩⟩)
    have allTwo (i) : (partGraph p).degree i = 2 := by rw [part_degree H,sz]
    have hd := degree_sum (partGraph p)
    simp only [allTwo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hd
    have count := count_mono (le_inf sub hg)
    exact ⟨v,hp,by omega⟩

theorem solution : DeepDiveExpansionFollowup9Target := by
  intro n k L hv
  exact ⟨fun _ => ⟨necessary hv,fun h => sufficient hv h.1 h.2⟩,
    greatest_count L hv,factor_threshold L hv⟩

end DeepDiveExpansionFollowup9
