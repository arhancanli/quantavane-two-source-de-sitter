import QGdSForm
import Mathlib.GroupTheory.Perm.Finite

/-! # The hypotheses can be satisfied: Minkowski solutions on the torus with one set of O-planes

For every set `K` with `3 ≤ 9 - p ≤ 5` there is an explicit solution of all equations with `Λ = 0`, one set of
O-planes along `K`, `H = e^{123}` and `F_{6-p}` the volume form of the remaining transverse directions.
So the hypotheses of the no-go theorems do not contradict each other; only `Λ > 0` does. -/

namespace QGdS
open Finset

namespace Torus
variable {n p q m k : ℕ}

theorem pv_alt (I : Finset (Fin n)) (k : ℕ) : Alt (perpVol I k) := by
  intro v σ
  unfold perpVol
  split_ifs with h
  · have := Matrix.det_permute' σ
      (Matrix.of fun i l => if (Iᶜ).orderEmbOfFin h i = v l then (1 : ℝ) else 0)
    exact this
  · simp

theorem pv_zero {I : Finset (Fin n)} {v : Fin k → Fin n} {i} (hi : v i ∈ I) :
    perpVol I k v = 0 := by
  unfold perpVol
  split_ifs with h
  · refine Matrix.det_eq_zero_of_column_eq_zero i fun j => ?_
    simp only [Matrix.of_apply]
    rw [if_neg]; intro e
    have := orderEmbOfFin_mem (Iᶜ) h j
    rw [e] at this; exact mem_compl.1 this hi
  · rfl

theorem pv_deg {I : Finset (Fin n)} (h : (Iᶜ).card ≠ k) : perpVol I k = 0 :=
  funext fun _ => dif_neg h

theorem pv_cases {I : Finset (Fin n)} (h : (Iᶜ).card = k) (v : Fin k → Fin n) :
    (∃ σ : Equiv.Perm (Fin k), v = ⇑((Iᶜ).orderEmbOfFin h) ∘ σ) ∨ (∃ i, v i ∈ I) ∨
      ∃ i j, i ≠ j ∧ v i = v j := by
  by_cases h1 : ∃ i, v i ∈ I
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∃ i j, i ≠ j ∧ v i = v j
  · exact Or.inr (Or.inr h2)
  left
  push Not at h1 h2
  have h3 : ∀ i, ∃ j, (Iᶜ).orderEmbOfFin h j = v i := by
    intro i
    have : v i ∈ Set.range ((Iᶜ).orderEmbOfFin h) := by
      rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_compl.2 (h1 i))
    exact this
  choose σ hσ using h3
  have inj : Function.Injective σ := by
    intro i j e
    by_contra hij
    exact h2 i j hij (by rw [← hσ i, ← hσ j, e])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), funext fun i => (hσ i).symm⟩

theorem pv_perm {I : Finset (Fin n)} (h : (Iᶜ).card = k) (σ : Equiv.Perm (Fin k)) :
    perpVol I k (⇑((Iᶜ).orderEmbOfFin h) ∘ σ) = sg σ := by
  rw [pv_alt, perpVol_self, mul_one]

/-- A form of top degree on `Iᶜ` is a multiple of the volume form. -/
theorem top {I : Finset (Fin n)} (h : (Iᶜ).card = k) {A : Ten n k} (hA : Alt A)
    (h0 : ∀ v, (∃ i, v i ∈ I) → A v = 0) (v) :
    A v = A ((Iᶜ).orderEmbOfFin h) * perpVol I k v := by
  rcases pv_cases h v with ⟨σ, rfl⟩ | h1 | ⟨i, j, hij, e⟩
  · rw [pv_perm, hA]; ring
  · obtain ⟨i, hi⟩ := h1
    rw [h0 v ⟨i, hi⟩, pv_zero hi, mul_zero]
  · rw [hA.eq_zero hij e, (pv_alt I k).eq_zero hij e, mul_zero]

theorem nsq_pv {I : Finset (Fin n)} (h : (Iᶜ).card = k) : nsq (perpVol I k) = 1 := by
  classical
  have : ∑ _σ : Equiv.Perm (Fin k), (1 : ℝ) = ∑ v, perpVol I k v * perpVol I k v := by
    refine sum_of_injOn (fun σ => ⇑((Iᶜ).orderEmbOfFin h) ∘ σ) ?_ (by simp) ?_ ?_
    · intro σ _ τ _ e
      exact Equiv.ext fun i => ((Iᶜ).orderEmbOfFin h).injective (congrFun e i)
    · intro v _ hv
      rcases pv_cases h v with ⟨σ, rfl⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e⟩
      · exact absurd ⟨σ, by simp, rfl⟩ hv
      · rw [pv_zero hi, mul_zero]
      · rw [(pv_alt I k).eq_zero hij e, mul_zero]
    · intro σ _
      show (1 : ℝ) = perpVol I k (⇑((Iᶜ).orderEmbOfFin h) ∘ σ) * perpVol I k (⇑((Iᶜ).orderEmbOfFin h) ∘ σ)
      rw [pv_perm, sg_mul_self]
  unfold nsq ip
  rw [← this]
  have h' : (k.factorial : ℝ) ≠ 0 := by positivity
  simp [Finset.card_univ, Fintype.card_perm, h']

theorem mem_of_pv {I : Finset (Fin n)} {v : Fin k → Fin n} (hv : perpVol I k v ≠ 0) {x} (hx : x ∉ I) :
    ∃ i, v i = x := by
  have h : (Iᶜ).card = k := by by_contra h; exact hv (by rw [pv_deg h]; rfl)
  rcases pv_cases h v with ⟨σ, rfl⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e⟩
  · have : x ∈ Set.range ((Iᶜ).orderEmbOfFin h) := by
      rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_compl.2 hx)
    obtain ⟨j, hj⟩ := this
    exact ⟨σ.symm j, by simp [hj]⟩
  · exact absurd (pv_zero hi) hv
  · exact absurd ((pv_alt I k).eq_zero hij e) hv

theorem cip_pv {I : Finset (Fin n)} (h : (Iᶜ).card = m + 1) (x y : Fin n) :
    cip (perpVol I (m + 1)) (perpVol I (m + 1)) x y = if x = y ∧ x ∉ I then 1 else 0 := by
  by_cases hx : x ∈ I
  · rw [if_neg (by tauto)]
    unfold cip
    rw [sum_eq_zero fun v _ => ?_, mul_zero]
    rw [pv_zero (i := 0) (by simpa using hx), zero_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos ⟨rfl, hx⟩, ← nsq_pv h]
    refine (nsq_eq_cip (pv_alt I _) x fun v hv => ?_).symm
    by_contra h0
    obtain ⟨i, hi⟩ := mem_of_pv h0 hx
    exact hv i hi
  · rw [if_neg (by tauto)]
    unfold cip
    rw [sum_eq_zero fun v _ => ?_, mul_zero]
    by_cases h0 : perpVol I (m + 1) (Fin.cons y v) = 0
    · rw [h0, mul_zero]
    obtain ⟨i, hi⟩ := mem_of_pv h0 hx
    have hi0 : i ≠ 0 := by rintro rfl; exact hxy (by simpa using hi.symm)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
    rw [(pv_alt I _).eq_zero (v := Fin.cons x v) (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
      (by simpa using hi.symm), zero_mul]

/-! The wedge product of two volume forms. -/

theorem wedge_alt (A : Ten n p) (B : Ten n q) : Alt (wedge A B) := by
  intro v σ
  unfold wedge
  rw [alt_asym]; ring

/-- One component of `A ∧ B` when `A` has no leg along the last `q` indices. -/
theorem wedge_split {A : Ten n p} {B : Ten n q} (hA : Alt A) (hB : Alt B) (v : Fin (p + q) → Fin n)
    (h : ∀ w : Fin p → Fin n, (∃ i j, w i = v (Fin.natAdd p j)) → A w = 0) :
    wedge A B v = A (v ∘ Fin.castAdd q) * B (v ∘ Fin.natAdd p) := by
  classical
  let Φ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) → Equiv.Perm (Fin (p + q)) :=
    fun x => finSumFinEquiv.permCongr (Equiv.Perm.sumCongr x.1 x.2)
  have Φl : ∀ x i, Φ x (Fin.castAdd q i) = Fin.castAdd q (x.1 i) := by
    intro x i; simp [Φ, Equiv.permCongr_apply]
  have Φr : ∀ x i, Φ x (Fin.natAdd p i) = Fin.natAdd p (x.2 i) := by
    intro x i; simp [Φ, Equiv.permCongr_apply]
  have Φs : ∀ x, sg (Φ x) = sg x.1 * sg x.2 := by
    intro x
    have : Equiv.Perm.sign (Φ x) = Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2 := by
      show Equiv.Perm.sign (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr x.1 x.2)) = _
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    unfold sg; rw [this]; push_cast; ring
  have key : ∑ _x : Equiv.Perm (Fin p) × Equiv.Perm (Fin q), A (v ∘ Fin.castAdd q) * B (v ∘ Fin.natAdd p)
      = ∑ σ : Equiv.Perm (Fin (p + q)),
        sg σ * (A ((v ∘ σ) ∘ Fin.castAdd q) * B ((v ∘ σ) ∘ Fin.natAdd p)) := by
    refine sum_of_injOn Φ ?_ (by simp) ?_ ?_
    · intro x _ y _ e
      have h1 : ∀ i, x.1 i = y.1 i := fun i => Fin.castAdd_injective p q (by rw [← Φl, ← Φl, e])
      have h2 : ∀ i, x.2 i = y.2 i := fun i => Fin.natAdd_injective q p (by rw [← Φr, ← Φr, e])
      exact Prod.ext (Equiv.ext h1) (Equiv.ext h2)
    · intro σ _ hσ
      by_cases hm : ∃ i j, σ (Fin.castAdd q i) = Fin.natAdd p j
      · obtain ⟨i, j, hij⟩ := hm
        rw [h _ ⟨i, j, by simp [hij]⟩]; ring
      · exfalso; apply hσ
        have : finSumFinEquiv.symm.permCongr σ ∈ (Equiv.Perm.sumCongrHom (Fin p) (Fin q)).range := by
          apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
          rintro _ ⟨i, rfl⟩
          have e : finSumFinEquiv.symm.permCongr σ (Sum.inl i)
              = finSumFinEquiv.symm (σ (Fin.castAdd q i)) := by simp [Equiv.permCongr_apply]
          rw [e]
          refine Fin.addCases (motive := fun z => σ (Fin.castAdd q i) = z →
            finSumFinEquiv.symm z ∈ Set.range Sum.inl) (fun a _ => ⟨a, by simp⟩)
            (fun b hb => absurd ⟨i, b, hb⟩ hm) (σ (Fin.castAdd q i)) rfl
        obtain ⟨x, hx⟩ := this
        refine ⟨x, by simp, ?_⟩
        have hx' : Equiv.Perm.sumCongr x.1 x.2 = finSumFinEquiv.symm.permCongr σ := hx
        show finSumFinEquiv.permCongr (Equiv.Perm.sumCongr x.1 x.2) = σ
        rw [hx']; ext z; simp [Equiv.permCongr_apply]
    · intro x _
      have a1 : (v ∘ Φ x) ∘ Fin.castAdd q = (v ∘ Fin.castAdd q) ∘ x.1 := by
        funext i; simp [Φl]
      have a2 : (v ∘ Φ x) ∘ Fin.natAdd p = (v ∘ Fin.natAdd p) ∘ x.2 := by
        funext i; simp [Φr]
      rw [a1, a2, hA, hB, Φs]
      have h1 := sg_mul_self x.1; have h2 := sg_mul_self x.2
      linear_combination (-(A (v ∘ Fin.castAdd q) * B (v ∘ Fin.natAdd p)) * sg x.2 * sg x.2) * h1
        - A (v ∘ Fin.castAdd q) * B (v ∘ Fin.natAdd p) * h2
  show 1 / ((p.factorial : ℝ) * q.factorial) * ∑ σ : Equiv.Perm (Fin (p + q)),
        sg σ * (A ((v ∘ σ) ∘ Fin.castAdd q) * B ((v ∘ σ) ∘ Fin.natAdd p)) = _
  rw [← key, sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (p.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (q.factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

theorem wedge_pv {I J K : Finset (Fin n)} (hK : K = I ∩ J) (hd : Disjoint Iᶜ Jᶜ) (hI : (Iᶜ).card = 3)
    (hc : (Kᶜ).card = 3 + (Jᶜ).card) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ q v, wedge (perpVol I 3) (perpVol J q) v = -(ε * perpVol K (3 + q) v) := by
  set c := wedge (perpVol I 3) (perpVol J (Jᶜ).card) ((Kᶜ).orderEmbOfFin hc) with hcdef
  have van : ∀ v, (∃ i, v i ∈ K) → wedge (perpVol I 3) (perpVol J (Jᶜ).card) v = 0 := by
    rintro v ⟨i, hi⟩
    rw [hK, mem_inter] at hi
    unfold wedge asym
    rw [sum_eq_zero fun σ _ => ?_, mul_zero]
    have e : (v ∘ σ) (σ.symm i) = v i := by simp
    refine mul_eq_zero_of_right _ ?_
    refine Fin.addCases (motive := fun z => (v ∘ σ) z = v i →
      perpVol I 3 ((v ∘ σ) ∘ Fin.castAdd _) * perpVol J _ ((v ∘ σ) ∘ Fin.natAdd 3) = 0)
      (fun a ha => ?_) (fun b hb => ?_) (σ.symm i) e
    · rw [pv_zero (I := I) (i := a) (by show (v ∘ σ) _ ∈ I; rw [ha]; exact hi.1), zero_mul]
    · rw [pv_zero (I := J) (i := b) (by show (v ∘ σ) _ ∈ J; rw [hb]; exact hi.2), mul_zero]
  have T := top hc (wedge_alt (perpVol I 3) (perpVol J (Jᶜ).card)) van
  have c2 : c ^ 2 = 1 := by
    let w : Fin (3 + (Jᶜ).card) → Fin n := Fin.append ((Iᶜ).orderEmbOfFin hI) ((Jᶜ).orderEmbOfFin rfl)
    have w1 : w ∘ Fin.castAdd _ = (Iᶜ).orderEmbOfFin hI := by funext i; simp [w]
    have w2 : w ∘ Fin.natAdd 3 = (Jᶜ).orderEmbOfFin rfl := by funext i; simp [w]
    have e : wedge (perpVol I 3) (perpVol J (Jᶜ).card) w = 1 := by
      rw [wedge_split (pv_alt I _) (pv_alt J _) w, w1, w2, perpVol_self, perpVol_self, mul_one]
      rintro u ⟨i, j, hij⟩
      refine pv_zero (i := i) ?_
      rw [hij]
      have : w (Fin.natAdd 3 j) = (Jᶜ).orderEmbOfFin rfl j := congrFun w2 j
      rw [this]
      have h1 := orderEmbOfFin_mem (Jᶜ) rfl j
      by_contra h2
      exact disjoint_left.1 hd (mem_compl.2 h2) h1
    have h1 := T w
    rw [e] at h1
    rcases pv_cases hc w with ⟨σ, hσ⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e'⟩
    · rw [hσ, pv_perm] at h1
      have h2 := sg_mul_self σ
      have : c = sg σ := by linear_combination (-c) * h2 - sg σ * h1
      rw [this, sq, h2]
    · rw [pv_zero hi, mul_zero] at h1; norm_num at h1
    · rw [(pv_alt K _).eq_zero hij e', mul_zero] at h1; norm_num at h1
  refine ⟨-c, by rw [neg_sq, c2], fun q v => ?_⟩
  by_cases hq : (Jᶜ).card = q
  · subst hq; rw [T v]; ring
  · rw [pv_deg hq, wedge_zero, pv_deg (I := K) (k := 3 + q) (by omega)]; simp

/-! The solution. -/

/-- Torus, `H = vol_{⊥I}`, `F = vol_{⊥J}`, one set of O-planes along `K = I ∩ J`. -/
noncomputable def cfg (I J K : Finset (Fin n)) (ε : ℝ) : Config n where
  f := fun _ _ _ => 0
  H := perpVol I 3
  F := fun q => perpVol J q
  t := fun S => if S = K then 1 else 0
  ε := fun _ => ε
  O := fun S => S = K
  Λ := 0

theorem legs_pv {I K : Finset (Fin n)} (hKI : K ⊆ I) {v : Fin k → Fin n} (hv : perpVol I k v ≠ 0) :
    legs K v = k := by
  have : ∀ i, v i ∉ K := fun i hi => hv (pv_zero (hKI hi))
  simp [legs, this]

theorem ip_zero_right (A : Ten n q) : ip A 0 = 0 := by simp [ip]
theorem ip_zero_left (A : Ten n q) : ip 0 A = 0 := by simp [ip]

theorem isSolution {I J K : Finset (Fin n)} {ε : ℝ} (hK : K = I ∩ J) (hd : Disjoint Iᶜ Jᶜ)
    (hI : (Iᶜ).card = 3) (hJ : (Jᶜ).card ≤ 2) (hc : (Kᶜ).card = 3 + (Jᶜ).card) (hε : ε ^ 2 = 1)
    (hw : ∀ q v, wedge (perpVol I 3) (perpVol J q) v = -(ε * perpVol K (3 + q) v)) :
    (cfg I J K ε).IsSolution := by
  have hKI : K ⊆ I := hK ▸ inter_subset_left
  have hKJ : K ⊆ J := hK ▸ inter_subset_right
  have src : ∀ m v, (cfg I J K ε).src m v = ε * perpVol K m v := by
    intro m v
    show ∑ S, ε * (if S = K then (1 : ℝ) else 0) * perpVol S m v = _
    rw [sum_eq_single K (fun S _ hS => by simp [hS]) (by simp)]; simp
  have T : ∑ S : Finset (Fin n), (if S = K then (1 : ℝ) else 0) = 1 := by simp
  have F2 : (cfg I J K ε).F2 = 1 := by
    show ∑ q ∈ range 7, nsq (perpVol J q) = 1
    rw [sum_eq_single (Jᶜ).card, nsq_pv rfl]
    · intro q _ hq; rw [pv_deg hq.symm, nsq_zero]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  have hF : ∀ q, q ≠ (Jᶜ).card → perpVol J q = 0 := fun q hq => pv_deg hq.symm
  have hS : ∀ m, m < 3 → ∀ v, perpVol K m v = 0 := fun m hm v => by
    rw [pv_deg (by omega)]; rfl
  refine ⟨⟨fun _ _ _ => by simp [cfg], fun _ _ _ _ => by simp [cfg], fun _ => by simp [cfg],
    pv_alt I 3, fun q => pv_alt J q, ?_, fun _ => hε, ?_, ?_, fun _ _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases Nat.even_or_odd (Jᶜ).card with h | h
    · left; intro q hq; refine hF q fun e => ?_
      rw [e] at hq; exact (Nat.not_odd_iff_even.2 h) hq
    · right; intro q hq; refine hF q fun e => ?_
      rw [e] at hq; exact (Nat.not_even_iff_odd.2 h) hq
  · show (if (univ : Finset (Fin n)) = K then (1 : ℝ) else 0) = 0
    have h0 : univ ≠ K := by
      intro e; have : (Kᶜ).card = 0 := by rw [← e]; simp
      omega
    rw [if_neg h0]
  · intro S hSK
    show (if S = K then (1 : ℝ) else 0) ≤ 0
    rw [if_neg (show ¬ S = K from hSK)]
  · rintro S rfl v hv
    show perpVol I 3 v = 0
    by_contra h0
    rw [legs_pv hKI h0] at hv; exact absurd hv (by decide)
  · rintro S rfl q v j hq ho
    show perpVol J q v = 0
    by_contra h0
    have h1 := legs_pv hKJ h0
    have h2 : q = (Jᶜ).card := by by_contra h; exact h0 (by rw [hF q h]; rfl)
    rw [h1] at ho
    rw [hc, ← h2] at hq ho
    push_cast at hq ho
    rw [Int.odd_iff] at ho; omega
  · rw [F2]; show 4 * (0 : ℝ) = ∑ S : Finset (Fin n), (if S = K then (1 : ℝ) else 0) - 1
    rw [T]; norm_num
  · show 0 = ∑ S : Finset (Fin n), (6 - ((Sᶜ).card : ℝ)) * (if S = K then (1 : ℝ) else 0)
      + 2 * nsq (perpVol I 3) - ∑ q ∈ range 7, (5 - (q : ℝ)) * nsq (perpVol J q)
    rw [sum_eq_single K (fun S _ hS => by simp [hS]) (by simp), if_pos rfl, nsq_pv hI,
      sum_eq_single (Jᶜ).card, nsq_pv rfl, hc]
    · push_cast; ring
    · intro q _ hq; rw [pv_deg hq.symm, nsq_zero, mul_zero]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · intro x y
    have e1 : ∑ m ∈ range 6, cip (perpVol J (m + 1)) (perpVol J (m + 1)) x y
        = if x = y ∧ x ∉ J then 1 else 0 := by
      rcases Nat.eq_zero_or_pos (Jᶜ).card with h | h
      · have hx : x ∈ J := by
          have := card_eq_zero.1 h
          by_contra h'; have := mem_compl.2 h'; rw [card_eq_zero.1 h] at this; simp at this
        rw [if_neg (by tauto)]
        exact sum_eq_zero fun m _ => by rw [hF (m + 1) (by omega), cip_zero]
      · obtain ⟨m0, hm⟩ : ∃ m0, (Jᶜ).card = m0 + 1 := ⟨(Jᶜ).card - 1, by omega⟩
        rw [sum_eq_single m0, cip_pv hm]
        · intro m _ hm'; rw [hF (m + 1) (by omega), cip_zero]
        · intro h'; exact absurd (mem_range.2 (by omega)) h'
    have e2 : ∑ S : Finset (Fin n), (if x ∈ S then (if S = K then (1 : ℝ) else 0) else 0)
        = if x ∈ K then 1 else 0 := by
      rw [sum_eq_single K (fun S _ hS => by simp [hS]) (by simp), if_pos rfl]
    have e3 : ric (fun _ _ _ : Fin n => (0 : ℝ)) x y = 0 := by simp [ric]
    rw [F2]
    show ric (fun _ _ _ : Fin n => (0 : ℝ)) x y = 1 / 2 * cip (perpVol I 3) (perpVol I 3) x y
      + 1 / 2 * ∑ m ∈ range 6, cip (perpVol J (m + 1)) (perpVol J (m + 1)) x y
      + if x = y then 1 / 2 * ∑ S : Finset (Fin n), (if x ∈ S then (if S = K then (1 : ℝ) else 0) else 0)
        - 1 / 4 * (∑ S : Finset (Fin n), (if S = K then (1 : ℝ) else 0) + 1) else 0
    rw [e1, e2, e3, T, cip_pv (m := 2) hI]
    have h1 : x ∈ K ↔ x ∈ I ∧ x ∈ J := by rw [hK, mem_inter]
    have h2 : x ∈ I ∨ x ∈ J := by
      by_contra h; push Not at h
      exact disjoint_left.1 hd (mem_compl.2 h.1) (mem_compl.2 h.2)
    by_cases hxy : x = y
    · by_cases a : x ∈ I <;> by_cases b : x ∈ J
      · simp [hxy ▸ a, hxy ▸ b, h1, hxy, a, b]; norm_num [hxy ▸ a, hxy ▸ b, hxy ▸ h1]
      · have : x ∉ K := fun h => b (h1.1 h).2
        rw [if_neg (by tauto), if_pos ⟨hxy, b⟩, if_pos hxy, if_neg this]; norm_num
      · have : x ∉ K := fun h => a (h1.1 h).1
        rw [if_pos ⟨hxy, a⟩, if_neg (by tauto), if_pos hxy, if_neg this]; norm_num
      · tauto
    · simp [hxy]
  · intro v; rw [src, hS 1 (by norm_num)]; ring
  · intro v; rw [src, hS 2 (by norm_num)]
    show dext (fun _ _ _ => 0) (perpVol J 1) v = _
    rw [dext_f0]; simp
  · intro v; rw [src]
    show dext (fun _ _ _ => 0) (perpVol J 2) v - wedge (perpVol I 3) (perpVol J 0) v = _
    rw [dext_f0, hw 0 v]; simp
  · intro v; rw [src]
    show dext (fun _ _ _ => 0) (perpVol J 3) v - wedge (perpVol I 3) (perpVol J 1) v = _
    rw [dext_f0, hw 1 v]; simp
  · intro v; rw [src]
    show dext (fun _ _ _ => 0) (perpVol J 4) v - wedge (perpVol I 3) (perpVol J 2) v = _
    rw [dext_f0, hw 2 v]; simp
  · intro v; rw [src]
    show dext (fun _ _ _ => 0) (perpVol J 5) v - wedge (perpVol I 3) (perpVol J 3) v = _
    rw [dext_f0, hw 3 v]; simp
  · intro v
    show dext (fun _ _ _ => 0) (perpVol I 3) v = 0
    rw [dext_f0]; rfl
  · intro B _
    show ip (dext (fun _ _ _ => 0) B) (perpVol I 3)
      + ∑ q ∈ range 5, ip (wedge B (perpVol J q)) (perpVol J (2 + q)) = 0
    rw [dext_f0, ip_zero_left, zero_add]
    refine sum_eq_zero fun q _ => ?_
    by_cases h : q = (Jᶜ).card
    · rw [hF (2 + q) (by omega), ip_zero_right]
    · rw [hF q h, wedge_zero, ip_zero_left]
  · show ip (perpVol I 3) (perpVol J 3) = 0
    rw [hF 3 (by omega), ip_zero_right]
  · intro m C _
    show ip (dext (fun _ _ _ => 0) C) (perpVol J (2 + m))
      - ip (wedge (perpVol I 3) C) (perpVol J (3 + (m + 1))) = 0
    rw [dext_f0, ip_zero_left, hF (3 + (m + 1)) (by omega), ip_zero_right, sub_zero]

end Torus

/-- **The hypotheses can be satisfied.** For every set `K` of internal directions with
`3 ≤ 9 - p ≤ 5` there is a solution of all equations on the torus with one set of O-planes along `K`,
`H ≠ 0` and `Λ = 0` (Minkowski). -/
theorem exists_minkowski_torus {n : ℕ} (K : Finset (Fin n)) (h3 : 3 ≤ (Kᶜ).card) (h5 : (Kᶜ).card ≤ 5) :
    ∃ D : Config n, D.IsSolution ∧ D.O K ∧ D.t K = 1 ∧ (∀ S, S ≠ K → D.t S = 0) ∧
      nsq D.H = 1 ∧ D.f = 0 ∧ D.Λ = 0 := by
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq h3
  have hK : K = Tᶜ ∩ (Kᶜ \ T)ᶜ := by
    ext x
    have := @hT x
    simp only [mem_inter, mem_compl, mem_sdiff] at *
    tauto
  have hd : Disjoint (Tᶜ)ᶜ ((Kᶜ \ T)ᶜ)ᶜ := by rw [compl_compl, compl_compl]; exact disjoint_sdiff
  have hI : ((Tᶜ)ᶜ).card = 3 := by rw [compl_compl, cT]
  have hJ : (((Kᶜ \ T)ᶜ)ᶜ).card = (Kᶜ).card - 3 := by rw [compl_compl, card_sdiff_of_subset hT, cT]
  have hc : (Kᶜ).card = 3 + (((Kᶜ \ T)ᶜ)ᶜ).card := by omega
  obtain ⟨ε, hε, hw⟩ := Torus.wedge_pv hK hd hI hc
  exact ⟨Torus.cfg Tᶜ (Kᶜ \ T)ᶜ K ε, Torus.isSolution hK hd hI (by omega) hc hε hw, rfl, if_pos rfl,
    fun S hS => if_neg hS, Torus.nsq_pv hI, rfl, rfl⟩

/-- `d = 4`, one set of O4-planes. -/
theorem minkowski_O4 : ∃ D : Config 6, D.IsSolution ∧ D.O {0} ∧ D.t {0} = 1 ∧
    (∀ S, S ≠ {0} → D.t S = 0) ∧ D.Λ = 0 := by
  obtain ⟨D, h1, h2, h3, h4, -, -, h5⟩ :=
    exists_minkowski_torus ({0} : Finset (Fin 6)) (by decide) (by decide)
  exact ⟨D, h1, h2, h3, h4, h5⟩

end QGdS
#print axioms QGdS.exists_minkowski_torus
#print axioms QGdS.minkowski_O4
