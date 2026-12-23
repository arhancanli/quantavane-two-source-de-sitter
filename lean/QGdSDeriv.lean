import QGdSForm

/-! # Derivations of the algebra: `tr(δ Ric) = 0`, action on forms

Tools for the case `det Q = 0` of Theorem 2 (O6-planes, `d = 4`). -/

namespace QGdS
open Finset
set_option maxHeartbeats 1600000

variable {n q m : ℕ} {f : Fin n → Fin n → Fin n → ℝ} {Δ : Fin n → Fin n → ℝ}

/-- `δ e_b = ∑ Δ a b e_a` is a derivation, `δ[e_b, e_c] = [δe_b, e_c] + [e_b, δe_c]`. -/
def IsDer (f : Fin n → Fin n → Fin n → ℝ) (Δ : Fin n → Fin n → ℝ) : Prop :=
  ∀ a b c, ∑ u, Δ a u * f u b c = ∑ u, (Δ u b * f a u c + Δ u c * f a b u)

/-- Action on forms, `(δA)(v₁, …) = ∑_i A(…, δv_i, …)`. -/
def der (Δ : Fin n → Fin n → ℝ) (A : Ten n q) : Ten n q :=
  fun v => ∑ i, ∑ u, Δ u (v i) * A (Function.update v i u)

section sums
variable (g : Fin n → Fin n → Fin n → Fin n → ℝ)
theorem p12 : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ b, ∑ a, ∑ c, ∑ d, g a b c d := sum_comm
theorem p23 : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ c, ∑ b, ∑ d, g a b c d :=
  sum_congr rfl fun _ _ => sum_comm
theorem p34 : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
end sums

/-- `tr(δ Ric) = 0`: the scalar curvature does not change along automorphisms. -/
theorem ric_der (an : ∀ a b c, f a b c = -f a c b) (hΔ : IsDer f Δ) :
    ∑ x, ∑ y, Δ x y * ric f x y = 0 := by
  have R : ∀ g : Fin n → Fin n → Fin n → ℝ, ∑ x, ∑ y, Δ x y * ∑ a, ∑ c, f a x c * g y a c
      = ∑ y, ∑ a, ∑ c, ∑ u, g y a c * (Δ a u * f u y c)
        - ∑ y, ∑ a, ∑ c, ∑ u, g y a c * (Δ u c * f a y u) := by
    intro g
    have e1 : ∑ x, ∑ y, Δ x y * ∑ a, ∑ c, f a x c * g y a c
        = ∑ y, ∑ a, ∑ c, ∑ x, g y a c * (Δ x y * f a x c) := by
      simp only [mul_sum]
      refine (p12 _).trans ((p23 _).trans ((p34 _).trans ?_))
      exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
        sum_congr rfl fun x _ => by ring
    rw [e1]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    have h := hΔ a y c
    rw [sum_add_distrib] at h
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h]; ring
  have S1 : ∑ x, ∑ y, Δ x y * ∑ a, ∑ c, f a x c * f c y a = 0 := by
    rw [R fun y a c => f c y a, sub_eq_zero]
    refine sum_congr rfl fun y _ => ?_
    refine (comm3 fun c u a => f c y a * (Δ a u * f u y c)).symm.trans ?_
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun u _ => by ring
  have S2 : ∑ x, ∑ y, Δ x y * ∑ a, ∑ c, f a x c * f a y c
      = ∑ x, ∑ y, Δ x y * ∑ b, ∑ c, f x b c * f y b c
        - ∑ x, ∑ y, Δ x y * ∑ a, ∑ c, f a x c * f a y c := by
    conv_lhs => rw [R fun y a c => f a y c]
    congr 1
    · simp only [mul_sum]
      refine (p12 _).trans ((p34 _).trans ((p23 _).trans ?_))
      exact sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
        sum_congr rfl fun c _ => by ring
    · simp only [mul_sum]
      refine (p12 _).trans ((p23 _).trans ((p34 _).trans ((p23 _).trans ((p12 _).trans
        ((p23 _).trans ?_)))))
      exact sum_congr rfl fun u _ => sum_congr rfl fun c _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun y _ => by rw [an a y c, an a y u]; ring
  have e : ∀ x y, Δ x y * ric f x y = -(1 / 2) * (Δ x y * ∑ a, ∑ c, f a x c * f c y a)
      - 1 / 2 * (Δ x y * ∑ a, ∑ c, f a x c * f a y c)
      + 1 / 4 * (Δ x y * ∑ b, ∑ c, f x b c * f y b c) := by
    intro x y; unfold ric; ring
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y]
  simp only [sum_add_distrib, sum_sub_distrib]
  simp only [← mul_sum (a := (-(1 / 2) : ℝ)), ← mul_sum (a := (1 / 2 : ℝ)), ← mul_sum (a := (1 / 4 : ℝ))]
  rw [S1]; linarith

/-- `⟨δA, A⟩ = ∑ Δ_xy ⟨ι_x A, ι_y A⟩`. -/
theorem ip_der {A : Ten n (m + 1)} (hA : Alt A) :
    ip (der Δ A) A = ∑ x, ∑ y, Δ x y * cip A A x y := by
  have key : ∀ i : Fin (m + 1), ∑ v, (∑ u, Δ u (v i) * A (Function.update v i u)) * A v
      = ∑ v, (∑ u, Δ u (v 0) * A (Function.update v 0 u)) * A v := by
    intro i
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl _)) _ _ fun v => ?_
    have e : (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl (Fin n))) v = v ∘ Equiv.swap 0 i := by
      ext; simp
    have e0 : (v ∘ Equiv.swap 0 i) 0 = v i := by simp
    have eu : ∀ u, Function.update (v ∘ Equiv.swap 0 i) 0 u
        = Function.update v i u ∘ Equiv.swap 0 i := by
      intro u; funext j
      by_cases hj : j = 0
      · subst hj; simp
      · have h2 : Equiv.swap 0 i j ≠ i := by
          intro h; apply hj
          have := congrArg (Equiv.swap 0 i) h
          simpa using this
        rw [Function.update_of_ne hj, Function.comp, Function.comp, Function.update_of_ne h2]
    have eA : ∀ w : Fin (m + 1) → Fin n, A (w ∘ Equiv.swap 0 i) = sg (Equiv.swap 0 i) * A w :=
      fun w => hA w _
    rw [e, e0, eA]
    simp only [eu, eA]
    have h1 : ∑ u, Δ u (v i) * (sg (Equiv.swap 0 i) * A (Function.update v i u))
        = sg (Equiv.swap 0 i) * ∑ u, Δ u (v i) * A (Function.update v i u) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [h1]
    linear_combination (-(∑ u, Δ u (v i) * A (Function.update v i u)) * A v)
      * sg_mul_self (Equiv.swap 0 i)
  have Z : ∑ v, (∑ u, Δ u (v 0) * A (Function.update v 0 u)) * A v
      = ∑ x, ∑ y, Δ x y * ∑ w : Fin m → Fin n, A (Fin.cons x w) * A (Fin.cons y w) := by
    rw [sum_cons]
    simp only [Fin.cons_zero, Fin.update_cons_zero, mul_sum, sum_mul]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin n)))
      (f := fun x y => ∑ w : Fin m → Fin n, Δ x y * (A (Fin.cons x w) * A (Fin.cons y w)))]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => by ring
  have W : ∑ v, der Δ A v * A v = (m + 1) * ∑ x, ∑ y, Δ x y *
      ∑ w : Fin m → Fin n, A (Fin.cons x w) * A (Fin.cons y w) := by
    unfold der
    simp only [sum_mul (s := (univ : Finset (Fin (m + 1))))]
    rw [sum_comm, sum_congr rfl fun i _ => key i, Z]; simp
  unfold ip cip
  rw [W, Nat.factorial_succ]
  have e : ∀ x y, Δ x y * (1 / (m.factorial : ℝ) * ∑ w : Fin m → Fin n, A (Fin.cons x w) * A (Fin.cons y w))
      = 1 / (m.factorial : ℝ) * (Δ x y * ∑ w : Fin m → Fin n, A (Fin.cons x w) * A (Fin.cons y w)) :=
    fun x y => by ring
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y]
  simp only [← mul_sum (a := (1 / (m.factorial : ℝ)))]
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

theorem der_two (A : Ten n 2) (a b) :
    der Δ A ![a, b] = ∑ u, Δ u a * A ![u, b] + ∑ u, Δ u b * A ![a, u] := by
  unfold der
  rw [Fin.sum_univ_two]
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    have : Function.update ![a, b] 0 u = ![u, b] := by funext i; fin_cases i <;> rfl
    rw [this]; rfl
  · refine sum_congr rfl fun u _ => ?_
    have : Function.update ![a, b] 1 u = ![a, u] := by funext i; fin_cases i <;> rfl
    rw [this]; rfl

theorem der_three (A : Ten n 3) (a b c) : der Δ A ![a, b, c] = ∑ u, Δ u a * A ![u, b, c]
    + ∑ u, Δ u b * A ![a, u, c] + ∑ u, Δ u c * A ![a, b, u] := by
  unfold der
  rw [Fin.sum_univ_three]
  congr 1
  · congr 1
    · refine sum_congr rfl fun u _ => ?_
      have : Function.update ![a, b, c] 0 u = ![u, b, c] := by funext i; fin_cases i <;> rfl
      rw [this]; rfl
    · refine sum_congr rfl fun u _ => ?_
      have : Function.update ![a, b, c] 1 u = ![a, u, c] := by funext i; fin_cases i <;> rfl
      rw [this]; rfl
  · refine sum_congr rfl fun u _ => ?_
    have : Function.update ![a, b, c] 2 u = ![a, b, u] := by funext i; fin_cases i <;> rfl
    rw [this]; rfl

/-- `d δA = δ dA` for two-forms. -/
theorem dext_der (an : ∀ a b c, f a b c = -f a c b) (hΔ : IsDer f Δ) (A : Ten n 2) (a b c) :
    dext f (der Δ A) ![a, b, c] = der Δ (dext f A) ![a, b, c] := by
  have K : ∀ a b c, ∑ v, f v a b * der Δ A ![v, c] = ∑ u, Δ u a * ∑ v, f v u b * A ![v, c]
      + ∑ u, Δ u b * ∑ v, f v a u * A ![v, c] + ∑ u, Δ u c * ∑ v, f v a b * A ![v, u] := by
    intro a b c
    simp only [der_two, mul_add, sum_add_distrib]
    congr 1
    · have e : ∑ v, f v a b * ∑ u, Δ u v * A ![u, c] = ∑ u, (∑ v, Δ u v * f v a b) * A ![u, c] := by
        simp only [mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [e, sum_congr rfl fun u _ => by rw [hΔ u a b]]
      simp only [sum_mul, mul_sum, add_mul, sum_add_distrib]
      congr 1
      · rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    · simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [dext_two an, der_three]
  simp only [dext_two an, sum_add_distrib, K, mul_neg, mul_add, sum_neg_distrib]
  ring

end QGdS
#print axioms QGdS.ric_der
#print axioms QGdS.ip_der
#print axioms QGdS.dext_der
