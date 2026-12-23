import QGdSForm
import QGdSTrace
import QGdSFrame

/-! # Theorem 4, type IIB: `d = 5` -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {n : ℕ}

theorem rotf_apply' (R : Fin n → Fin n → ℝ) (f : Fin n → Fin n → Fin n → ℝ) (a b c) :
    rotf R f a b c = ∑ x, ∑ z, R a x * R c z * ∑ y, R b y * f x y z := by
  unfold rotf rot
  simp only [sum_cons (q := 2), sum_cons (q := 1), sum_cons (q := 0)]
  simp only [Finset.univ_unique, sum_singleton, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_three]
  show R a x * R b y * R c z * f x y z = _
  ring

/-- Structure constants that are even under the reflection of all directions but `e_k`. -/
structure AlgK (k : Fin n) (f : Fin n → Fin n → Fin n → ℝ) : Prop where
  anti : ∀ a b c, f a b c = -f a c b
  jac : ∀ e a b c, ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) = 0
  pf : ∀ a b c, Odd (legs {k} ![a, b, c]) → f a b c = 0

theorem legs_one {q} (k : Fin n) (v : Fin q → Fin n) :
    legs {k} v = ∑ i, if v i = k then 0 else 1 := by simp [legs]

namespace AlgK
variable {k : Fin n} {f : Fin n → Fin n → Fin n → ℝ} (s : AlgK k f)
include s

theorem f3 {x y z} (hx : x ≠ k) (hy : y ≠ k) (hz : z ≠ k) : f x y z = 0 :=
  s.pf x y z (by rw [legs_one, Fin.sum_univ_three]; simp [hx, hy, hz]; decide)
theorem fkk (x) : f x k k = 0 := by linarith [s.anti x k k]
theorem fkkx (x) : f k k x = 0 := by
  by_cases hx : x = k
  · rw [hx, s.fkk]
  · exact s.pf _ _ _ (by rw [legs_one, Fin.sum_univ_three]; simp [hx])
theorem fkxk (x) : f k x k = 0 := by rw [s.anti, s.fkkx, neg_zero]
theorem fx (x y) : f x y k = -f x k y := s.anti _ _ _

theorem jacA (e a b c) : f k a b * f e k c + f k b c * f e k a + f k c a * f e k b = 0 := by
  by_cases ha : a = k
  · subst ha; simp [s.fkkx, s.fkxk, s.fkk]
  by_cases hb : b = k
  · subst hb; simp [s.fkkx, s.fkxk, s.fkk]
  by_cases hc : c = k
  · subst hc; simp [s.fkkx, s.fkxk, s.fkk]
  rw [← s.jac e a b c, sum_eq_single k]
  · intro u _ hu; rw [s.f3 hu ha hb, s.f3 hu hb hc, s.f3 hu hc ha]; ring
  · simp

/-- If `ad e_k ≠ 0` then `A ∧ A = 0`. -/
theorem plucker (hN : ∃ a b, f a k b ≠ 0) (a b c e) :
    f k a b * f k c e - f k a c * f k b e + f k a e * f k b c = 0 := by
  have an := s.anti k
  have P1 : ∀ x a b c e, f x k c * (f k a b * f k c e - f k a c * f k b e + f k a e * f k b c) = 0 := by
    intro x a b c e
    linear_combination f k c e * s.jacA x a b c + f k a c * s.jacA x b c e - f k b c * s.jacA x a c e
      - f x k c * f k a c * an b e + f x k c * f k b c * an a e - f k c e * f x k b * an c a
  by_contra hP
  obtain ⟨x, m, hm⟩ := hN
  have z : ∀ x, f x k a = 0 ∧ f x k b = 0 ∧ f x k c = 0 ∧ f x k e = 0 := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (mul_eq_zero.1 (P1 x c e a b)).resolve_right fun h => hP ?_
      rw [an c a, an e b, an c b, an e a] at h; linarith
    · refine (mul_eq_zero.1 (P1 x e c b a)).resolve_right fun h => hP ?_
      rw [an e b, an c a, an e a, an c b, an e c, an b a] at h; linarith
    · exact (mul_eq_zero.1 (P1 x a b c e)).resolve_right hP
    · refine (mul_eq_zero.1 (P1 x b a e c)).resolve_right fun h => hP ?_
      rw [an b a, an e c] at h; linarith
  have w : ∀ u v, (∀ x, f x k u = 0) → (∀ x, f x k v = 0) → f k u v = 0 := by
    intro u v hu hv
    have := s.jacA x u v m
    rw [hu, hv] at this
    simp at this; exact this.resolve_right hm
  apply hP
  rw [w a b (fun x => (z x).1) (fun x => (z x).2.1), w a c (fun x => (z x).1) (fun x => (z x).2.2.1),
    w a e (fun x => (z x).1) (fun x => (z x).2.2.2)]; ring

/-- Lemma (facts)(i): for `A = 0` the trace of `Ric` over the abelian ideal vanishes. -/
theorem trace_zero (hA : ∀ a b, f k a b = 0) : ∑ x, ric f x x = ric f k k := by
  have P : ∑ x, ∑ a, ∑ c, f a x c * f c x a = ∑ a, ∑ c, f a k c * f c k a := by
    refine sum_eq_single k (fun x _ hx => sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_) (by simp)
    by_cases hc : c = k
    · rw [hc, hA, mul_zero]
    by_cases ha : a = k
    · rw [ha, hA, zero_mul]
    rw [s.f3 ha hx hc, zero_mul]
  have N1 : ∑ x, ∑ a, ∑ c, f a x c * f a x c = 2 * ∑ a, ∑ c, f a k c * f a k c := by
    have e : ∀ x a c, f a x c * f a x c = (if x = k then f a k c * f a k c else 0)
        + (if c = k then f a k x * f a k x else 0) := by
      intro x a c
      by_cases hx : x = k <;> by_cases hc : c = k
      · simp [hx, hc, s.fkk]
      · simp [hx, hc]
      · rw [if_neg hx, if_pos hc, hc, s.fx]; ring
      · by_cases ha : a = k
        · simp [hx, hc, ha, hA]
        · simp [hx, hc, s.f3 ha hx hc]
    rw [sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => e x a c]
    simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
    rw [sum_comm (γ := Fin n)]; ring
  have N2 : ∑ x, ∑ a, ∑ c, f x a c * f x a c = ∑ x, ∑ a, ∑ c, f a x c * f a x c := sum_comm
  have Z : ∑ b, ∑ c, f k b c * f k b c = 0 := by simp [hA]
  unfold ric
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [P, N2, N1, Z]; ring

end AlgK

/-! The volume forms. -/

theorem perpVol_alt (I : Finset (Fin n)) (k : ℕ) : Alt (perpVol I k) := by
  intro v σ
  unfold perpVol
  split_ifs with h
  · have := Matrix.det_permute' σ
      (Matrix.of fun i l => if (Iᶜ).orderEmbOfFin h i = v l then (1 : ℝ) else 0)
    exact this
  · simp

theorem perpVol_zero {I : Finset (Fin n)} {k : ℕ} {v : Fin k → Fin n} {i} (hi : v i ∈ I) :
    perpVol I k v = 0 := by
  unfold perpVol
  split_ifs with h
  · refine Matrix.det_eq_zero_of_column_eq_zero i fun j => ?_
    simp only [Matrix.of_apply]
    rw [if_neg]; intro e
    have := orderEmbOfFin_mem (Iᶜ) h j
    rw [e] at this; exact mem_compl.1 this hi
  · rfl

theorem perpVol_pair {k d : Fin n} (h : k ≠ d) : perpVol ({k, d}ᶜ) 2 ![k, d] ≠ 0 := by
  have hc : (({k, d} : Finset (Fin n))ᶜᶜ).card = 2 := by rw [compl_compl, card_pair h]
  have h1 := perpVol_self (({k, d} : Finset (Fin n))ᶜ) hc
  set e := (({k, d} : Finset (Fin n))ᶜᶜ).orderEmbOfFin hc with he
  have m : ∀ i, e i = k ∨ e i = d := fun i => by
    have h2 : ∀ x, x ∈ (({k, d} : Finset (Fin n))ᶜ)ᶜ → x = k ∨ x = d := fun x hx => by
      simpa using hx
    exact h2 _ (orderEmbOfFin_mem _ hc i)
  have ne : e 0 ≠ e 1 := fun h => by have := e.injective h; exact absurd this (by decide)
  have ev : (e : Fin 2 → Fin n) = ![e 0, e 1] := by funext i; fin_cases i <;> rfl
  intro h0
  rw [ev] at h1
  rcases m 0 with a | a <;> rcases m 1 with b | b
  · exact ne (a.trans b.symm)
  · rw [a, b, h0] at h1; norm_num at h1
  · rw [a, b, (perpVol_alt _ 2).two, h0] at h1; norm_num at h1
  · exact ne (a.trans b.symm)

/-- The current of each contributing source set is closed, `d vol_{⊥I} = 0`. -/
def Config.Closed (D : Config n) : Prop :=
  ∀ I m, (Iᶜ).card = m + 1 → D.t I ≠ 0 → ∀ v, dext D.f (perpVol I (m + 1)) v = 0

/-- The Einstein equation contracted with a frame vector of a rotated frame. -/
theorem Config.Core.ein_rot {D : Config n} (hD : D.Core) {R : Fin n → Fin n → ℝ} (hR : Orth R) (z) :
    ric (rotf R D.f) z z = 1 / 2 * cip (rot R D.H) (rot R D.H) z z
      + 1 / 2 * ∑ m ∈ range 6, cip (rot R (D.F (m + 1))) (rot R (D.F (m + 1))) z z
      + 1 / 2 * ∑ a, R z a ^ 2 * ∑ I, (if a ∈ I then D.t I else 0)
      - 1 / 4 * (∑ I, D.t I + D.F2) := by
  have h' : ric D.f = fun x y => 1 / 2 * cip D.H D.H x y
      + 1 / 2 * (∑ m ∈ range 6, cip (D.F (m + 1)) (D.F (m + 1)) x y)
      + 1 * ((if x = y then 1 / 2 * ∑ I, (if x ∈ I then D.t I else 0)
        - 1 / 4 * (∑ I, D.t I + D.F2) else 0)) := by
    funext x y; rw [hD.ein, one_mul]
  have h4 : conj R (fun x y => if x = y then 1 / 2 * ∑ I, (if x ∈ I then D.t I else 0)
        - 1 / 4 * (∑ I, D.t I + D.F2) else 0) z z
      = 1 / 2 * ∑ a, R z a ^ 2 * ∑ I, (if a ∈ I then D.t I else 0)
      - 1 / 4 * (∑ I, D.t I + D.F2) := by
    unfold conj
    have r := hR.row z z
    rw [if_pos rfl] at r
    calc _ = ∑ a, (1 / 2 * (R z a ^ 2 * ∑ I, (if a ∈ I then D.t I else 0))
          - R z a * R z a * (1 / 4 * (∑ I, D.t I + D.F2))) :=
          sum_congr rfl fun a _ => by simp; ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_mul, r]; ring
  rw [ric_rot hR, h', conj_lin, h4, cip_rot hR,
    conj_sum (range 6) (fun m => cip (D.F (m + 1)) (D.F (m + 1)))]
  simp_rw [cip_rot hR]; ring

namespace Config.Core

variable {D : Config 5}

/-- `d = 5`, type IIB. -/
theorem five_iib (hD : D.Core) (hB : ∀ q, Even q → D.F q = 0)
    (hc : D.Closed ∨ ∀ I J, (Iᶜ).card = 2 → (Jᶜ).card = 2 → D.t I ≠ 0 → D.t J ≠ 0 → I = J) :
    ¬ 0 < D.Λ := by
  intro hL
  -- an O5 set is present
  have t0 : ∀ I : Finset (Fin 5), (Iᶜ).card ≠ 2 → (Iᶜ).card ≠ 4 → D.t I = 0 := fun I h2 h4 =>
    hD.iib_t (by norm_num) hB I h2 h4 (by have := card_le I; omega)
  have L1 := hD.L1; have L2 := hD.L2
  unfold Config.F2 at L1
  simp only [sum_range_succ, sum_range_zero, hB 0 (by decide), hB 2 (by decide), hB 4 (by decide),
    hB 6 (by decide), nsq_zero] at L1 L2
  push_cast at L1 L2
  have p1 := nsq_nonneg D.H; have p2 := nsq_nonneg (D.F 1); have p3 := nsq_nonneg (D.F 3)
  have p5 := nsq_nonneg (D.F 5)
  obtain ⟨I, hI, hpos⟩ : ∃ I, (Iᶜ).card = 4 ∧ 0 < D.t I := by
    by_contra h; push Not at h
    have : ∑ I, (6 - ((Iᶜ).card : ℝ)) * D.t I ≥ 4 * ∑ I, D.t I := by
      rw [mul_sum]; refine sum_le_sum fun I _ => ?_
      by_cases h4 : (Iᶜ).card = 4
      · rw [h4]; have := h I h4; push_cast; linarith
      by_cases h2 : (Iᶜ).card = 2
      · rw [h2]; push_cast; linarith
      · rw [t0 I h2 h4]; simp
    linarith
  have hO : D.O I := by by_contra h'; linarith [hD.dbrane _ h']
  obtain ⟨k, rfl⟩ : ∃ k, I = {k} := by clear * - hI; revert I; decide
  -- projections
  have pf := hD.projf _ hO
  have pH := hD.parH hO
  have pF1 := hD.parF hO hI 1 1 1 2 (by norm_num) (by norm_num)
  have pF3 := hD.parF hO hI 3 0 0 2 (by norm_num) (by norm_num)
  have pF5 := hD.parF hO hI 5 1 (-1) 1 (by norm_num) (by norm_num)
  have F5 : D.F 5 = 0 := by
    funext v
    by_cases hv : Function.Injective v
    · apply pF5
      rw [legs_one, hv.bijective_of_finite.sum_comp (fun x => if x = k then 0 else 1)]
      clear * -; revert k; decide
    · simp only [Function.Injective, not_forall] at hv
      obtain ⟨a, b, h, hab⟩ := hv
      exact (hD.altF 5).eq_zero hab h
  have s : AlgK k D.f := ⟨hD.anti, hD.jac, pf⟩
  -- which sets contribute
  have t4 : ∀ J : Finset (Fin 5), (Jᶜ).card = 4 → J ≠ {k} → D.t J = 0 := by
    intro J hJ hne
    refine hD.t_zero hJ ?_
    have hl : legs {k} ((Jᶜ).orderEmbOfFin hJ) = 3 := by
      rw [legs_enum]; clear * - hJ hne; revert J k; decide
    rw [← hD.bi3, dext_par pf pF3 _ (by rw [hl]; decide), wedge_par pH pF1 _ (by rw [hl]; decide),
      sub_zero]
  have t2 : ∀ J : Finset (Fin 5), (Jᶜ).card = 2 → (∀ d, J ≠ {k, d}ᶜ) → D.t J = 0 := by
    intro J hJ hne
    refine hD.t_zero hJ ?_
    have hl : legs {k} ((Jᶜ).orderEmbOfFin hJ) = 2 := by
      rw [legs_enum]; clear * - hJ hne; revert J k; decide
    rw [← hD.bi1, dext_par pf pF1 _ (by rw [hl]; decide)]
  set τ : Fin 5 → ℝ := fun d => D.t {k, d}ᶜ with hτ
  have τk : τ k = 0 := t0 _ (by clear * -; revert k; decide) (by clear * -; revert k; decide)
  have reidx : ∀ g : Finset (Fin 5) → ℝ, ∑ J, g J * D.t J = g {k} * D.t {k}
      + ∑ d, g {k, d}ᶜ * τ d := by
    intro g
    have inj : Function.Injective fun d : Fin 5 => ({k, d}ᶜ : Finset (Fin 5)) := by
      clear * -; revert k; decide
    have nm : ({k} : Finset (Fin 5)) ∉ univ.image fun d : Fin 5 => ({k, d}ᶜ : Finset (Fin 5)) := by
      clear * -; revert k; decide
    rw [← sum_image (s := univ) (g := fun d : Fin 5 => ({k, d}ᶜ : Finset (Fin 5)))
      (f := fun J => g J * D.t J) (fun a _ b _ h => inj h),
      ← sum_insert (f := fun J => g J * D.t J) nm]
    refine (sum_subset (subset_univ _) fun J _ hJ => ?_).symm
    rw [mem_insert, mem_image, not_or] at hJ
    have : D.t J = 0 := by
      by_cases h2 : (Jᶜ).card = 2
      · exact t2 J h2 fun d h => hJ.2 ⟨d, mem_univ _, h.symm⟩
      by_cases h4 : (Jᶜ).card = 4
      · exact t4 J h4 hJ.1
      · exact t0 J h2 h4
    rw [this, mul_zero]
  have T : ∑ J, D.t J = D.t {k} + ∑ d, τ d := by simpa using reidx fun _ => 1
  have U : ∑ J, (6 - ((Jᶜ).card : ℝ)) * D.t J = 2 * D.t {k} + 4 * ∑ d, τ d := by
    rw [reidx fun J => 6 - ((Jᶜ).card : ℝ), hI, mul_sum]
    congr 1
    · norm_num
    · refine sum_congr rfl fun d _ => ?_
      by_cases hd : d = k
      · rw [hd, τk]; simp
      · rw [show ((({k, d} : Finset (Fin 5))ᶜ)ᶜ).card = 2 by
          rw [compl_compl, card_pair (Ne.symm hd)]]; norm_num
  have Sx : ∀ a, a ≠ k → ∑ J, (if a ∈ J then D.t J else 0) = ∑ d, τ d - τ a := by
    intro a ha
    have := reidx fun J => if a ∈ J then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at this
    rw [this, if_neg (by simpa using ha), zero_add]
    have : ∀ d, (if a ∈ ({k, d}ᶜ : Finset (Fin 5)) then τ d else 0)
        = τ d - if d = a then τ d else 0 := by
      intro d
      by_cases h : d = a
      · simp [h]
      · have : a ≠ d := fun e => h e.symm
        simp [h, ha, this]
    rw [sum_congr rfl fun d _ => this d, sum_sub_distrib, sum_ite_eq']; simp
  have Sk : ∑ J, (if k ∈ J then D.t J else 0) = D.t {k} := by
    have := reidx fun J => if k ∈ J then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at this
    rw [this]; simp
  rw [T] at L1; rw [U] at L2
  rw [F5, nsq_zero] at L1 L2
  have e5 : D.t {k} = 8 * D.Λ + nsq D.H + nsq (D.F 3) := by linarith
  have e7 : nsq (D.F 1) = 4 * D.Λ + nsq D.H + ∑ d, τ d := by linarith
  have F2 : D.F2 = nsq (D.F 1) + nsq (D.F 3) := by
    unfold Config.F2
    simp only [sum_range_succ, sum_range_zero, hB 0 (by decide), hB 2 (by decide), hB 4 (by decide),
      hB 6 (by decide), F5, nsq_zero]; ring
  -- components along `e_k`
  have Hk : cip D.H D.H k k = 0 := by
    have : ∀ v : Fin 2 → Fin 5, D.H (Fin.cons k v) = 0 := by
      intro v
      by_cases h : ∃ i, v i = k
      · obtain ⟨i, hi⟩ := h
        exact hD.altH.eq_zero (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm (by simp [hi])
      · push Not at h
        exact pH _ (by rw [legs_cons, legs_one, Fin.sum_univ_two]; simp [h] <;> decide)
    unfold cip; simp [this]
  have F1k : D.F 1 ![k] = 0 := pF1 _ (by rw [legs_one]; simp)
  have F3k : cip (D.F 3) (D.F 3) k k = nsq (D.F 3) :=
    (nsq_eq_cip (hD.altF 3) k fun v hv => pF3 v (by rw [legs_one]; simp [hv]; decide)).symm
  have Ek := hD.ein k k
  rw [if_pos rfl, Hk, Sk, T, F2] at Ek
  simp only [sum_range_succ, sum_range_zero, hB 2 (by decide), hB 4 (by decide), hB 6 (by decide),
    F5, cip_zero, Nat.reduceAdd, F3k, zero_add] at Ek
  rw [cip1, F1k] at Ek
  by_cases hA : ∀ a b, D.f k a b = 0
  · -- `A = 0`
    have tr := s.trace_zero hA
    have : ∑ x, ric D.f x x = 1 / 2 * (3 * nsq D.H) + 1 / 2 * (nsq (D.F 1) + 3 * nsq (D.F 3))
        + (1 / 2 * (D.t {k} + 3 * ∑ d, τ d) - 5 / 4 * (D.t {k} + ∑ d, τ d + D.F2)) := by
      have e : ∀ x, ric D.f x x = 1 / 2 * cip D.H D.H x x
          + 1 / 2 * (cip (D.F 1) (D.F 1) x x + cip (D.F 3) (D.F 3) x x)
          + (1 / 2 * ∑ I, (if x ∈ I then D.t I else 0) - 1 / 4 * (D.t {k} + ∑ d, τ d + D.F2)) := by
        intro x
        rw [hD.ein x x, if_pos rfl, T]
        simp only [sum_range_succ, sum_range_zero, hB 2 (by decide), hB 4 (by decide),
          hB 6 (by decide), F5, cip_zero, Nat.reduceAdd]; ring
      have c1 := sum_cip D.H; have c2 := sum_cip (D.F 1); have c3 := sum_cip (D.F 3)
      push_cast at c1 c2 c3
      have c4 : ∑ x, ∑ I, (if x ∈ I then D.t I else 0) = D.t {k} + 3 * ∑ d, τ d := by
        rw [sum_comm]
        have : ∀ I : Finset (Fin 5), ∑ x, (if x ∈ I then D.t I else 0) = (I.card : ℝ) * D.t I := by
          intro I; simp
        simp only [this]
        rw [reidx fun J => (J.card : ℝ), mul_sum]
        congr 1
        · simp
        · refine sum_congr rfl fun d _ => ?_
          by_cases hd : d = k
          · rw [hd, τk]; simp
          · rw [show (({k, d} : Finset (Fin 5))ᶜ).card = 3 by
              rw [card_compl, card_pair (Ne.symm hd)]; rfl]; norm_num
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, c1, c2, c3, c4]
      simp; ring
    rw [tr, Ek, F2, e5, e7] at this
    linarith
  by_cases hN : ∀ a b, D.f a k b = 0
  · -- `N = 0`
    have fu : ∀ u, u ≠ k → ∀ a b, D.f u a b = 0 := by
      intro u hu a b
      by_cases ha : a = k
      · rw [ha, hN]
      by_cases hb : b = k
      · rw [hb, s.fx, hN, neg_zero]
      exact s.f3 hu ha hb
    have τ0 : ∀ d, τ d = 0 := by
      intro d
      by_cases hd : d = k
      · rw [hd, τk]
      have hc : ((({k, d} : Finset (Fin 5))ᶜ)ᶜ).card = 2 := by
        rw [compl_compl, card_pair (Ne.symm hd)]
      refine hD.t_zero hc ?_
      set v := ((({k, d} : Finset (Fin 5))ᶜ)ᶜ).orderEmbOfFin hc
      have ev : (v : Fin 2 → Fin 5) = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [← hD.bi1, ev, dext_one hD.anti, neg_eq_zero]
      refine sum_eq_zero fun u _ => ?_
      by_cases hu : u = k
      · rw [hu, F1k, mul_zero]
      · rw [fu u hu, zero_mul]
    have ts : ∑ d, τ d = 0 := sum_eq_zero fun d _ => τ0 d
    rw [ts] at e7 Ek
    let A : Ten 5 2 := fun v => D.f k (v 0) (v 1)
    let Om : Ten 5 2 := fun u => D.F 3 (Fin.cons k u)
    have hA' : nsq A = 2 * D.Λ + nsq (D.F 3) := by
      have : ric D.f k k = 1 / 2 * nsq A := by
        rw [nsq2]; unfold ric; simp only [hN, A]
        simp [sq]; ring
      rw [this, e5, e7] at Ek; linarith
    have hO' : nsq Om = nsq (D.F 3) := by rw [← F3k]; rfl
    have hv := ((({k} : Finset (Fin 5))ᶜ).orderEmbOfFin hI).injective
    set v : Fin 4 → Fin 5 := ⇑((({k} : Finset (Fin 5))ᶜ).orderEmbOfFin hI)
    have hd : dext D.f (D.F 3) v = -wedge A Om v := by
      rw [dext_eq]; unfold wedge
      have : con (p := 2) (q := 2) (ften D.f) (D.F 3)
          = fun w => A (w ∘ Fin.castAdd 2) * Om (w ∘ Fin.natAdd 2) := by
        funext w; unfold con
        rw [sum_eq_single k]
        · rfl
        · intro u _ hu
          exact mul_eq_zero_of_left (fu u hu _ _) _
        · simp
      rw [this]; norm_num [Nat.factorial]
    have b : D.t {k} ^ 2 = D.src 4 v ^ 2 := hD.t_sq hI
    rw [← hD.bi3, hd] at b
    have q1 := wedge_sq_le A Om (v := v) hv
    have q2 := wedge_sq_le D.H (D.F 1) (v := v) hv
    rw [hA', hO'] at q1; rw [e7, add_zero] at q2
    set x := wedge A Om v; set y := wedge D.H (D.F 1) v
    have a1 : |x| ≤ nsq (D.F 3) + D.Λ := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    have a2 : |y| ≤ nsq D.H + 2 * D.Λ := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    have a3 : |D.t {k}| = |-x - y| := (sq_eq_sq_iff_abs_eq_abs _ _).1 b
    have a4 : |-x - y| ≤ |x| + |y| := by
      rw [show -x - y = -(x + y) by ring, abs_neg]; exact abs_add_le x y
    have := le_abs_self (D.t {k})
    linarith
  -- `rk A = 2`: a unit vector `Z ∈ ker A` orthogonal to `F₁`
  push Not at hA hN
  obtain ⟨q, p, hqp⟩ := hA
  obtain ⟨Z, ZZ, hZ⟩ := exists_unit_perp (n := 5) (k := 4) (by norm_num)
    ![fun b => if b = k then 1 else 0, fun b => D.f k b p, fun b => D.f k b q, fun b => D.F 1 ![b]]
  have z0 : Z k = 0 := by simpa using hZ 0
  have z1 : ∑ a, D.f k a p * Z a = 0 := by simpa using hZ 1
  have z2 : ∑ a, D.f k a q * Z a = 0 := by simpa using hZ 2
  have z3 : ∑ a, D.F 1 ![a] * Z a = 0 := by simpa using hZ 3
  have AZ : ∀ c, ∑ a, D.f k a c * Z a = 0 := by
    intro c
    refine (mul_eq_zero.1 (?_ : D.f k q p * ∑ a, D.f k a c * Z a = 0)).resolve_left hqp
    have : D.f k q p * ∑ a, D.f k a c * Z a
        = D.f k c p * ∑ a, D.f k a q * Z a - D.f k c q * ∑ a, D.f k a p * Z a := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by linear_combination Z a * s.plucker hN a c q p
    rw [this, z1, z2]; ring
  have NZ : ∀ x, ∑ a, D.f x k a * Z a = 0 := by
    intro x
    refine (mul_eq_zero.1 (?_ : D.f k q p * ∑ a, D.f x k a * Z a = 0)).resolve_left hqp
    have : D.f k q p * ∑ a, D.f x k a * Z a
        = D.f x k q * ∑ a, D.f k a p * Z a - D.f x k p * ∑ a, D.f k a q * Z a := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by
        linear_combination Z a * s.jacA x q p a - Z a * D.f x k q * hD.anti k p a
    rw [this, z1, z2]; ring
  -- the 7-brane directions are orthogonal to `Z`
  have dZ : ∀ d, τ d ≠ 0 → Z d = 0 := by
    intro d hd
    have hdk : d ≠ k := fun h => hd (h ▸ τk)
    have c2 : ∀ d, d ≠ k → ((({k, d} : Finset (Fin 5))ᶜ)ᶜ).card = 2 := fun d hd => by
      rw [compl_compl, card_pair (Ne.symm hd)]
    have W := perpVol_pair (Ne.symm hdk)
    have Wz : ∀ x y : Fin 5, ¬ (x = k ∨ x = d) ∨ ¬ (y = k ∨ y = d) →
        perpVol ({k, d}ᶜ) 2 ![x, y] = 0 := by
      intro x y h
      rcases h with h | h
      · exact perpVol_zero (i := 0) (by simpa using h)
      · exact perpVol_zero (i := 1) (by simpa using h)
    rcases hc with hc | hc
    · -- closed currents: `d ∧ A = 0`
      have h0 : ∀ a b, a ≠ d → b ≠ d → D.f k a b = 0 := by
        intro a b ha hb
        by_cases hak : a = k
        · rw [hak, s.fkkx]
        by_cases hbk : b = k
        · rw [hbk, s.fkxk]
        have := hc _ 1 (c2 d hdk) hd ![a, b, d]
        rw [dext_two hD.anti, neg_eq_zero, sum_eq_single k] at this
        · rw [Wz k a (Or.inr (by tauto)), Wz k b (Or.inr (by tauto))] at this
          simp only [mul_zero, sub_zero, add_zero] at this
          exact (mul_eq_zero.1 this).resolve_right W
        · intro u _ hu
          rw [Wz u a (Or.inr (by tauto)), Wz u b (Or.inr (by tauto))]
          by_cases hud : u = d
          · rw [hud, (perpVol_alt _ 2).eq_zero (v := ![d, d]) (i := 0) (j := 1) (by decide) rfl]; ring
          · rw [Wz u d (Or.inl (by tauto))]; ring
        · simp
      obtain ⟨c, hcd, hc0⟩ : ∃ c, c ≠ d ∧ D.f k d c ≠ 0 := by
        by_cases h1 : q = d
        · refine ⟨p, fun h2 => hqp ?_, h1 ▸ hqp⟩
          rw [h1, h2]; linarith [hD.anti k d d]
        · refine ⟨q, h1, fun h2 => hqp ?_⟩
          by_cases h3 : p = d
          · rw [h3, hD.anti, h2, neg_zero]
          · exact h0 q p h1 h3
      have := AZ c
      rw [sum_eq_single d (fun a _ ha => by rw [h0 a c ha hcd, zero_mul]) (by simp)] at this
      exact (mul_eq_zero.1 this).resolve_left hc0
    · -- at most one 7-brane set: `N^T F₁ = ± t_d d`
      have e : ∀ z, -∑ u, D.f u k z * D.F 1 ![u]
          = D.ε {k, d}ᶜ * τ d * perpVol ({k, d}ᶜ) 2 ![k, z] := by
        intro z
        rw [← dext_one hD.anti, hD.bi1]
        refine sum_eq_single _ (fun J _ hJ => ?_) (by simp)
        by_cases h2 : (Jᶜ).card = 2
        · have : D.t J = 0 := by
            by_contra h; exact hJ (hc J _ h2 (c2 d hdk) h hd)
          rw [this]; ring
        · unfold perpVol; rw [dif_neg h2, mul_zero]
      have h1 : ∑ z, Z z * (-∑ u, D.f u k z * D.F 1 ![u]) = 0 := by
        have : ∑ z, Z z * (-∑ u, D.f u k z * D.F 1 ![u])
            = -∑ u, D.F 1 ![u] * ∑ z, D.f u k z * Z z := by
          simp only [mul_sum, ← sum_neg_distrib]
          rw [sum_comm]
          exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by ring
        rw [this]; simp [NZ]
      simp only [e] at h1
      rw [sum_eq_single d] at h1
      · have := mul_ne_zero (mul_ne_zero (hD.eps_ne {k, d}ᶜ) hd) W
        exact (mul_eq_zero.1 h1).resolve_right this
      · intro z _ hz
        by_cases hzk : z = k
        · rw [hzk, z0, zero_mul]
        · rw [Wz k z (Or.inr (by tauto))]; ring
      · simp
  -- the frame with `Z` as first vector
  obtain ⟨R, hR, r0⟩ := exists_orth ({0} : Finset (Fin 5)) (fun _ => Z)
    (by intro i hi j hj; rw [mem_singleton] at hi hj; subst hi hj; simpa [sq] using ZZ)
  have r0 := r0 0 (by simp)
  have fz : ∀ a c, rotf R D.f a 0 c = 0 := by
    intro a c
    rw [rotf_apply', r0]
    refine sum_eq_zero fun x _ => sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    by_cases hx : x = k
    · rw [hx, ← AZ z]; exact sum_congr rfl fun _ _ => mul_comm _ _
    by_cases hz : z = k
    · rw [hz, ← neg_zero, ← NZ x, ← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by rw [s.fx]; ring
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : y = k
    · rw [hy, z0, zero_mul]
    · rw [s.f3 hx hy hz, mul_zero]
  have rp : 0 ≤ ric (rotf R D.f) 0 0 := by
    unfold ric; simp only [fz]
    have : 0 ≤ ∑ b, ∑ c, rotf R D.f 0 b c * rotf R D.f 0 b c :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
    simp; linarith
  have E := hD.ein_rot hR 0
  simp only [sum_range_succ, sum_range_zero, hB 2 (by decide), hB 4 (by decide), hB 6 (by decide),
    F5, Nat.reduceAdd, zero_add] at E
  have r00 : ∀ q, rot R (0 : Ten 5 q) = 0 := fun q => funext rot_zero
  simp only [r00, cip_zero, add_zero] at E
  have b1 := cip_le (hD.altH.rot (R := R)) 0
  have b3 := cip_le ((hD.altF 3).rot (R := R)) 0
  rw [nsq_rot hR] at b1 b3
  have b2 : cip (rot R (D.F 1)) (rot R (D.F 1)) 0 0 = 0 := by
    have : rot R (D.F 1) ![0] = 0 := by
      rw [show (![0] : Fin 1 → Fin 5) = Fin.cons 0 ![] from rfl, rot_cons, r0, ← z3]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_comm]; congr 1; simp [rot]; rfl
    rw [cip1, this, zero_mul]
  have b4 : ∑ a, R 0 a ^ 2 * ∑ I, (if a ∈ I then D.t I else 0) = ∑ d, τ d := by
    have : ∀ a, R 0 a ^ 2 * ∑ I, (if a ∈ I then D.t I else 0) = R 0 a ^ 2 * ∑ d, τ d := by
      intro a
      by_cases ha : a = k
      · rw [r0, ha, z0]; ring
      · rw [Sx a ha]
        by_cases h : τ a = 0
        · rw [h, sub_zero]
        · rw [r0, dZ a h]; ring
    simp only [this]; rw [← sum_mul, r0, ZZ, one_mul]
  rw [b2, b4, T, F2] at E
  linarith

end Config.Core

/-- **Theorem 4, type IIB.** `d = 5`: no solution with `Λ > 0` in type IIB if (b) the current of
every contributing set is closed, or (a) at most one set of 7-branes contributes. The 5-brane sets
are arbitrary (orthogonal). The flux equations and `dH = 0` are not used. -/
theorem no_deSitter_d5_IIB {D : Config 5} (hD : D.Core) (hB : ∀ q, Even q → D.F q = 0)
    (hc : D.Closed ∨ ∀ I J, (Iᶜ).card = 2 → (Jᶜ).card = 2 → D.t I ≠ 0 → D.t J ≠ 0 → I = J) :
    ¬ 0 < D.Λ := hD.five_iib hB hc

end QGdS
#print axioms QGdS.no_deSitter_d5_IIB
