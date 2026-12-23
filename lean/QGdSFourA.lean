import QGdSForm
import QGdSTrace

/-! # One set of O4-planes, `d = 4`: the system in a frame, rotations, Step 1 -/

namespace QGdS
open Finset

variable {n : ℕ}

theorem rotf_apply (R : Fin n → Fin n → ℝ) (f : Fin n → Fin n → Fin n → ℝ) (a b c) :
    rotf R f a b c = ∑ x, ∑ y, ∑ z, R a x * R b y * R c z * f x y z := by
  unfold rotf rot
  simp only [sum_cons (q := 2), sum_cons (q := 1), sum_cons (q := 0)]
  simp [Fin.prod_univ_three, ften]; rfl

theorem rot_two (R : Fin n → Fin n → ℝ) (A : Ten n 2) (a b) :
    rot R A ![a, b] = ∑ x, ∑ y, R a x * R b y * A ![x, y] := by
  unfold rot
  simp only [sum_cons (q := 1), sum_cons (q := 0)]
  simp [Fin.prod_univ_two]; rfl

/-- The equations with one set of sources along `e_k` (`p = 4`), type IIA, after the O4 projection.
`t` is the source contribution. The last field is the result of Step 1. -/
structure Sys4 (k : Fin 6) (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q)
    (J : (q : ℕ) → Ten 6 q) (Λ t : ℝ) : Prop where
  E : Eqs f H F (fun x y => if x = k ∧ y = k then t else 0) J Λ t t
  J3 : ∀ v, J 3 v = 0
  pf : ∀ a b c, Odd (legs {k} ![a, b, c]) → f a b c = 0
  pH : ∀ v, Odd (legs {k} v + 1) → H v = 0
  pW : ∀ v, Odd (legs {k} v + 0) → F 2 v = 0
  pG : ∀ v, Odd (legs {k} v + 1) → F 4 v = 0
  F0 : F 0 = 0
  F6 : F 6 = 0
  Fo : ∀ q, Odd q → F q = 0

section
variable {k : Fin 6} {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

theorem legs_single {q} (k : Fin n) (v : Fin q → Fin n) :
    legs {k} v = ∑ i, if v i = k then 0 else 1 := by simp [legs]

theorem Sys4.rotate (s : Sys4 k f H F J Λ t) {R : Fin 6 → Fin 6 → ℝ} (hR : Orth R) {k' : Fin 6}
    (hk : ∀ b, R k' b = if b = k then 1 else 0) :
    Sys4 k' (rotf R f) (rot R H) (fun q => rot R (F q)) (fun q => rot R (J q)) Λ t := by
  have hk' : ∀ a, a ≠ k' → R a k = 0 := fun a ha => by
    have := hR.row a k'; simpa [hk, ha] using this
  have hb : ∀ a b, (a ∈ ({k'} : Finset (Fin 6)) ↔ b ∈ ({k} : Finset (Fin 6))) ∨ R a b = 0 := by
    intro a b
    by_cases h1 : a = k' <;> by_cases h2 : b = k
    · left; simp [h1, h2]
    · right; rw [h1, hk, if_neg h2]
    · right; rw [h2, hk' a h1]
    · left; simp [h1, h2]
  refine ⟨?_, ?_, ?_, rot_par hb s.pH, rot_par hb s.pW, rot_par hb s.pG, ?_, ?_, ?_⟩
  · have := s.E.rotate hR
    convert this using 1
    funext x y; unfold conj
    have : ∀ a b, R x a * R y b * (if a = k ∧ b = k then t else 0)
        = if a = k then (if b = k then R x k * R y k * t else 0) else 0 := by
      intro a b; by_cases h1 : a = k <;> by_cases h2 : b = k <;> simp [h1, h2]
    simp only [this]
    have e : ∀ x, R x k = if x = k' then 1 else 0 := by
      intro x; split_ifs with h
      · rw [h, hk, if_pos rfl]
      · exact hk' x h
    simp only [e]
    by_cases h1 : x = k' <;> by_cases h2 : y = k' <;> simp [h1, h2]
  · intro v; show rot R (J 3) v = 0
    rw [show J 3 = 0 from funext s.J3, rot_zero]
  · intro a b c h
    exact rot_par (A := ften f) (s := 0) hb (fun v hv => s.pf _ _ _ (by
      have : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
      rw [this]; exact hv)) ![a, b, c] h
  · funext v; show rot R (F 0) v = 0; rw [s.F0, rot_zero]
  · funext v; show rot R (F 6) v = 0; rw [s.F6, rot_zero]
  · intro q hq; funext v; show rot R (F q) v = 0; rw [s.Fo q hq, rot_zero]

/-- If `ad e_k` vanishes in the new frame, it vanishes in the old one. -/
theorem ne_rotate {R : Fin 6 → Fin 6 → ℝ} (hR : Orth R) {k' : Fin 6}
    (hk : ∀ b, R k' b = if b = k then 1 else 0) (h : ∀ a b, rotf R f a k' b = 0) (a b) :
    f a k b = 0 := by
  have hk' : ∀ a, a ≠ k' → R a k = 0 := fun a ha => by
    have := hR.row a k'; simpa [hk, ha] using this
  have := rot_inv hR (ften f) ![a, k, b]
  rw [show ften f ![a, k, b] = f a k b from rfl] at this
  rw [← this]
  unfold rot
  refine sum_eq_zero fun w _ => ?_
  by_cases hw : w 1 = k'
  · refine mul_eq_zero_of_right _ ?_
    have h1 := h (w 0) (w 2)
    unfold rotf at h1
    rw [← hw, show ![w 0, w 1, w 2] = w by funext i; fin_cases i <;> rfl] at h1
    exact h1
  · refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (1 : Fin 3)) ?_) _
    exact hk' _ hw

namespace Sys4
variable (s : Sys4 k f H F J Λ t)
include s

theorem traces : t = 6 * Λ + nsq H + nsq (F 4) ∧ nsq (F 2) = 2 * Λ + nsq H := by
  have h1 := s.E.L1; have h2 := s.E.L2
  simp only [sum_range_succ, sum_range_zero, s.F0, s.F6, s.Fo 1 (by decide), s.Fo 3 (by decide),
    s.Fo 5 (by decide), nsq_zero] at h1 h2
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Equations (4E), (4Z). -/
theorem ein (x y) : ric f x y = 1 / 2 * cip H H x y + 1 / 2 * cip (F 2) (F 2) x y
    + 1 / 2 * cip (F 4) (F 4) x y + if x = y then (if x = k then
      1 / 2 * (6 * Λ + nsq H + nsq (F 4)) else 0) - (2 * Λ + 1 / 2 * nsq H + 1 / 2 * nsq (F 4))
      else 0 := by
  obtain ⟨h1, h2⟩ := s.traces
  rw [s.E.ein x y]
  simp only [sum_range_succ, sum_range_zero, s.F0, s.F6, s.Fo 1 (by decide), s.Fo 3 (by decide),
    s.Fo 5 (by decide), nsq_zero, cip_zero, Nat.reduceAdd, h2, h1]
  by_cases hxy : x = y
  · subst hxy; by_cases hx : x = k <;> simp [hx] <;> ring
  · have : ¬ (x = k ∧ y = k) := fun h => hxy (h.1.trans h.2.symm)
    simp [hxy, this]; ring

theorem f3 {x y z} (hx : x ≠ k) (hy : y ≠ k) (hz : z ≠ k) : f x y z = 0 :=
  s.pf x y z (by rw [legs_single, Fin.sum_univ_three]; simp [hx, hy, hz]; decide)
theorem fkk (x) : f x k k = 0 := by linarith [s.E.anti x k k]
theorem fkkx (x) : f k k x = 0 := by
  by_cases hx : x = k
  · rw [hx, s.fkk]
  · exact s.pf _ _ _ (by rw [legs_single, Fin.sum_univ_three]; simp [hx])
theorem fkxk (x) : f k x k = 0 := by rw [s.E.anti, s.fkkx, neg_zero]
theorem fx (x y) : f x y k = -f x k y := s.E.anti _ _ _
theorem faa (x y) : f x y y = 0 := by linarith [s.E.anti x y y]

theorem Hk (a b) : H ![k, a, b] = 0 := by
  by_cases ha : a = k
  · exact s.E.altH.eq_zero (i := 0) (j := 1) (by decide) (by simp [ha])
  by_cases hb : b = k
  · exact s.E.altH.eq_zero (i := 0) (j := 2) (by decide) (by simp [hb])
  exact s.pH _ (by rw [legs_single, Fin.sum_univ_three]; simp [ha, hb]; decide)
theorem Wk (a) : F 2 ![k, a] = 0 := by
  by_cases ha : a = k
  · exact (s.E.altF 2).eq_zero (i := 0) (j := 1) (by decide) (by simp [ha])
  exact s.pW _ (by rw [legs_single, Fin.sum_univ_two]; simp [ha])
theorem Wk' (a) : F 2 ![a, k] = 0 := by rw [(s.E.altF 2).two, s.Wk, neg_zero]
theorem G0 (v) (h : ∀ i, v i ≠ k) : F 4 v = 0 :=
  s.pG v (by rw [legs_single]; simp [h]; decide)

theorem nsqG : nsq (F 4) = cip (F 4) (F 4) k k := nsq_eq_cip (s.E.altF 4) k s.G0

/-- Equation (4E) and (R0). -/
theorem ric_kk : ric f k k = Λ + 1 / 2 * nsq (F 4) := by
  have hH : cip H H k k = 0 := by rw [cip3]; simp [s.Hk]
  have hW : cip (F 2) (F 2) k k = 0 := by rw [cip2]; simp [s.Wk]
  rw [s.ein, hH, hW, ← s.nsqG]; simp; ring

/-- The two-form `A`. -/
theorem A_ne (hL : 0 < Λ) : ∃ a b, f k a b ≠ 0 := by
  by_contra h; push Not at h
  have h1 := s.ric_kk
  have h2 : ric f k k = -(1 / 4) * ∑ a, ∑ c, (f a k c + f c k a) ^ 2 := by
    unfold ric
    have : ∑ a, ∑ c, (f a k c + f c k a) ^ 2 = 2 * ∑ a, ∑ c, f a k c * f c k a
        + 2 * ∑ a, ∑ c, f a k c * f a k c := by
      have e : ∑ a, ∑ c, f c k a * f c k a = ∑ a, ∑ c, f a k c * f a k c := sum_comm
      calc _ = ∑ a, ∑ c, f c k a * f c k a + ∑ a, ∑ c, f a k c * f a k c
            + 2 * ∑ a, ∑ c, f a k c * f c k a := by
            simp only [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
        _ = _ := by rw [e]; ring
    rw [this]; simp [h]; ring
  have h3 : 0 ≤ ∑ a, ∑ c, (f a k c + f c k a) ^ 2 :=
    sum_nonneg fun a _ => sum_nonneg fun c _ => sq_nonneg _
  linarith [nsq_nonneg (F 4)]

/-- **Step 1**, second half: `N = 0` contradicts the tadpole condition. -/
theorem N_ne (hL : 0 < Λ) (hJ : ∃ v, Function.Injective v ∧ J 5 v ^ 2 = t ^ 2) :
    ∃ a b, f a k b ≠ 0 := by
  by_contra h; push Not at h
  obtain ⟨v, hv, hJv⟩ := hJ
  obtain ⟨ht, hW⟩ := s.traces
  have h1 := s.ric_kk
  let A : Ten 6 2 := fun v => f k (v 0) (v 1)
  let Om : Ten 6 3 := fun u => F 4 (Fin.cons k u)
  have hA : nsq A = 2 * Λ + nsq (F 4) := by
    have : ric f k k = 1 / 2 * nsq A := by
      rw [nsq2]; unfold ric; simp only [h, A]
      simp [sq]; ring
    linarith
  have hO : nsq Om = nsq (F 4) := by rw [s.nsqG]; rfl
  have hd : dext f (F 4) v = -wedge A Om v := by
    rw [dext_eq]; unfold wedge
    have : con (p := 2) (q := 3) (ften f) (F 4)
        = fun w => A (w ∘ Fin.castAdd 3) * Om (w ∘ Fin.natAdd 2) := by
      funext w; unfold con
      rw [sum_eq_single k]
      · rfl
      · intro u _ hu
        refine mul_eq_zero_of_left ?_ _
        show f u (w (Fin.castAdd 3 0)) (w (Fin.castAdd 3 1)) = 0
        by_cases h1 : w (Fin.castAdd 3 0) = k
        · rw [h1]; exact h _ _
        by_cases h2 : w (Fin.castAdd 3 1) = k
        · rw [h2, s.fx, h, neg_zero]
        exact s.f3 hu h1 h2
      · simp
    rw [this]; norm_num [Nat.factorial]
  have b := s.E.bi4 v
  rw [hd] at b
  have q1 := wedge_sq_le A Om (v := v) hv
  have q2 := wedge_sq_le H (F 2) (v := v) hv
  rw [hA, hO] at q1; rw [hW] at q2
  have g := nsq_nonneg (F 4); have hh := nsq_nonneg H
  set x := wedge A Om v; set y := wedge H (F 2) v
  have a1 : |x| ≤ nsq (F 4) + Λ := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have a2 : |y| ≤ nsq H + Λ := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have a3 : |t| = |J 5 v| := (sq_eq_sq_iff_abs_eq_abs _ _).1 hJv.symm
  have a4 : |J 5 v| ≤ |x| + |y| := by
    rw [← b, show -x - y = -(x + y) by ring, abs_neg]; exact abs_add_le x y
  have := le_abs_self t
  linarith

/-- The Jacobi identity (jac). -/
theorem jacA (e a b c) : f k a b * f e k c + f k b c * f e k a + f k c a * f e k b = 0 := by
  by_cases ha : a = k
  · subst ha; simp [s.fkkx, s.fkxk, s.fkk]
  by_cases hb : b = k
  · subst hb; simp [s.fkkx, s.fkxk, s.fkk]
  by_cases hc : c = k
  · subst hc; simp [s.fkkx, s.fkxk, s.fkk]
  rw [← s.E.jac e a b c, sum_eq_single k]
  · intro u _ hu; rw [s.f3 hu ha hb, s.f3 hu hb hc, s.f3 hu hc ha]; ring
  · simp

/-- **Step 1**, first half: `A ∧ A = 0`. -/
theorem plucker (hN : ∃ a b, f a k b ≠ 0) (a b c e) :
    f k a b * f k c e - f k a c * f k b e + f k a e * f k b c = 0 := by
  have P1 : ∀ x a b c e, f x k c * (f k a b * f k c e - f k a c * f k b e + f k a e * f k b c) = 0 := by
    intro x a b c e
    linear_combination f k c e * s.jacA x a b c + f k a c * s.jacA x b c e - f k b c * s.jacA x a c e
      - f x k c * f k a c * s.E.anti k b e + f x k c * f k b c * s.E.anti k a e
      - f k c e * f x k b * s.E.anti k c a
  by_contra hP
  obtain ⟨x, m, hm⟩ := hN
  have z : ∀ x, f x k a = 0 ∧ f x k b = 0 ∧ f x k c = 0 ∧ f x k e = 0 := by
    intro x
    have an := s.E.anti k
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := P1 x c e a b
      refine (mul_eq_zero.1 this).resolve_right fun h => hP ?_
      rw [an c a, an e b, an c b, an e a] at h; linarith
    · have := P1 x e c b a
      refine (mul_eq_zero.1 this).resolve_right fun h => hP ?_
      rw [an e b, an c a, an e a, an c b, an e c, an b a] at h; linarith
    · exact (mul_eq_zero.1 (P1 x a b c e)).resolve_right hP
    · have := P1 x b a e c
      refine (mul_eq_zero.1 this).resolve_right fun h => hP ?_
      rw [an b a, an e c] at h; linarith
  have w : ∀ u v, (∀ x, f x k u = 0) → (∀ x, f x k v = 0) → f k u v = 0 := by
    intro u v hu hv
    have := s.jacA x u v m
    rw [hu, hv] at this
    simp at this; exact this.resolve_right hm
  apply hP
  rw [w a b (fun x => (z x).1) (fun x => (z x).2.1), w a c (fun x => (z x).1) (fun x => (z x).2.2.1),
    w a e (fun x => (z x).1) (fun x => (z x).2.2.2)]; ring

end Sys4
end
end QGdS
