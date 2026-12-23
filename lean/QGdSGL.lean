import QGdSOsixFull
import QGdSDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Forms and brackets in a frame that need not be orthonormal

`rot R A` are the components of `A` in the basis `e'_a = ∑ R a x e_x`, for any matrix `R`. The equations between
forms (`d`, `∧`) do not use the metric, so they may be checked in the basis in which the algebra is simplest. -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {n q m : ℕ} {f g : Fin n → Fin n → Fin n → ℝ} {R P Δ : Fin n → Fin n → ℝ} {w : Fin n → ℝ}

/-- `P` is the inverse matrix of `R`. -/
structure Inv (R P : Fin n → Fin n → ℝ) : Prop where
  l : ∀ a b, ∑ x, R a x * P x b = if a = b then 1 else 0
  r : ∀ x y, ∑ a, P x a * R a y = if x = y then 1 else 0

theorem Inv.symm (h : Inv R P) : Inv P R := ⟨h.r, h.l⟩

/-- `g` are the structure constants of `f` in the basis `R`: `[e'_b, e'_c] = ∑ g a b c e'_a`. -/
def Hom (f g : Fin n → Fin n → Fin n → ℝ) (R : Fin n → Fin n → ℝ) : Prop :=
  ∀ b c x, ∑ a, g a b c * R a x = ∑ y, ∑ z, R b y * R c z * f x y z

theorem rot_inv' (h : Inv R P) (A : Ten n q) (v) : rot P (rot R A) v = A v := by
  induction q with
  | zero =>
    have : ∀ w, A w = A v := fun w => congrArg A (Subsingleton.elim _ _)
    simp [rot, this]
  | succ q ih =>
    rw [← Fin.cons_self_tail v, rot_cons]
    simp_rw [rot_cons A]
    have h1 : ∀ b, rot P
        (fun w => ∑ c, R b c * rot R (fun w => A (Fin.cons c w)) w) (Fin.tail v)
        = ∑ c, R b c * A (Fin.cons c (Fin.tail v)) := by
      intro b
      rw [rot_sum univ (fun c w => R b c * rot R (fun w => A (Fin.cons c w)) w)]
      exact sum_congr rfl fun c _ => by rw [rot_mul, ih]
    simp_rw [h1, mul_sum]
    rw [sum_comm]
    have : ∀ c, ∑ b, P (v 0) b * (R b c * A (Fin.cons c (Fin.tail v)))
        = (if v 0 = c then 1 else 0) * A (Fin.cons c (Fin.tail v)) := by
      intro c; rw [← h.r, sum_mul]; exact sum_congr rfl fun a _ => by ring
    simp [this]

theorem rot_inj (h : Inv R P) {A B : Ten n q} (e : ∀ v, rot R A v = rot R B v) (v) : A v = B v := by
  rw [← rot_inv' h A v, ← rot_inv' h B v, show rot R A = rot R B from funext e]

theorem rot_add (S T : Ten n q) (v) : rot R (fun w => S w + T w) v = rot R S v + rot R T v := by
  unfold rot; rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by ring

theorem rot_ften (x) (u : Fin 2 → Fin n) :
    rot R (fun w : Fin 2 → Fin n => ften f (Fin.cons x w)) u = ∑ y, ∑ z, R (u 0) y * R (u 1) z * f x y z := by
  have h := rot_two R (fun w : Fin 2 → Fin n => ften f (Fin.cons x w)) (u 0) (u 1)
  have e : ![u 0, u 1] = u := by funext i; fin_cases i <;> rfl
  rw [e] at h; exact h

theorem con_gl (h : Hom f g R) (A : Ten n (m + 1)) (v) :
    con (p := 2) (ften g) (rot R A) v = rot R (con (p := 2) (ften f) A) v := by
  have e1 : con (p := 2) (ften g) (rot R A) v = ∑ x, (∑ a, g a (v (Fin.castAdd m 0)) (v (Fin.castAdd m 1)) * R a x)
      * rot R (fun w => A (Fin.cons x w)) (v ∘ Fin.natAdd 2) := by
    unfold con
    simp_rw [rot_cons, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  have e2 : con (p := 2) (ften f) A = fun w => ∑ x, ften f (Fin.cons x (w ∘ Fin.castAdd m)) *
    A (Fin.cons x (w ∘ Fin.natAdd 2)) := rfl
  rw [e1, e2, rot_sum univ (fun x w => ften f (Fin.cons x (w ∘ Fin.castAdd m)) * A (Fin.cons x (w ∘ Fin.natAdd 2)))]
  refine sum_congr rfl fun x _ => ?_
  rw [h, ← rot_ten (fun w : Fin 2 → Fin n => ften f (Fin.cons x w)) (fun w => A (Fin.cons x w)) v, rot_ften]
  rfl

theorem dext_gl (h : Hom f g R) (A : Ten n (m + 1)) (v) : dext g (rot R A) v = rot R (dext f A) v := by
  have e : dext f A = fun v => -(1 / (2 * (m.factorial : ℝ))) * asym (con (p := 2) (ften f) A) v := rfl
  rw [dext_eq, e, rot_mul, ← asym_rot]
  congr 2; funext w; exact con_gl h _ w

/-! Derivations that are diagonal in the new basis. -/

theorem der_cons (A : Ten n (q + 1)) (a) (u : Fin q → Fin n) : der Δ A (Fin.cons a u)
    = ∑ c, Δ c a * A (Fin.cons c u) + der Δ (fun w => A (Fin.cons a w)) u := by
  unfold der
  rw [Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.cons_zero, Fin.update_cons_zero]
  · simp only [Fin.cons_succ, Fin.cons_update]

theorem der_gl (h : ∀ a c, ∑ b, R a b * Δ c b = w a * R a c) (A : Ten n q) (v) :
    rot R (der Δ A) v = (∑ i, w (v i)) * rot R A v := by
  induction q with
  | zero => simp [rot, der]
  | succ q ih =>
    rw [← Fin.cons_self_tail v]
    generalize v 0 = a; generalize Fin.tail v = u
    have e1 : rot R (der Δ A) (Fin.cons a u) = ∑ b, R a b * (∑ c, Δ c b * rot R (fun w => A (Fin.cons c w)) u
        + (∑ i, w (u i)) * rot R (fun w => A (Fin.cons b w)) u) := by
      rw [rot_cons]
      refine sum_congr rfl fun b _ => ?_
      congr 1
      simp only [der_cons]
      rw [rot_add, rot_sum univ (fun c w => Δ c b * A (Fin.cons c w)), ih]
      congr 1
      exact sum_congr rfl fun c _ => rot_mul _ _ _
    have e2 : ∑ b, R a b * ∑ c, Δ c b * rot R (fun w => A (Fin.cons c w)) u
        = w a * ∑ c, R a c * rot R (fun w => A (Fin.cons c w)) u := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← mul_assoc, ← h, sum_mul]
      exact sum_congr rfl fun b _ => by ring
    rw [e1, rot_cons, Fin.sum_univ_succ]
    simp only [mul_add, sum_add_distrib, Fin.cons_zero, Fin.cons_succ]
    rw [e2, add_mul]
    congr 1
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- The derivation with eigenvalues `w` in the basis `R`. -/
def diagDer (R P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (x y : Fin n) : ℝ := ∑ a, P y a * w a * R a x

theorem diagDer_spec (h : Inv R P) (a c) : ∑ b, R a b * diagDer R P w c b = w a * R a c := by
  unfold diagDer
  simp only [mul_sum]
  rw [sum_comm]
  have : ∀ d, ∑ b, R a b * (P b d * w d * R d c) = (if a = d then 1 else 0) * (w d * R d c) := by
    intro d; rw [← h.l, sum_mul]; exact sum_congr rfl fun b _ => by ring
  simp [this]

theorem isDer_gl (h : Inv R P) (hH : Hom f g R)
    (hw : ∀ (X : Fin n → ℝ) b c, ∑ d, g d b c * ((w d - w b - w c) * X d) = 0) : IsDer f (diagDer R P w) := by
  have hΔ := diagDer_spec (w := w) h
  set Δ := diagDer R P w
  intro a b c
  have key : ∀ v, rot R (fun u : Fin 2 → Fin n => ∑ u', Δ a u' * f u' (u 0) (u 1)
      - ∑ u', (Δ u' (u 0) * f a u' (u 1) + Δ u' (u 1) * f a (u 0) u')) v = rot R (0 : Ten n 2) v := by
    intro v
    have ev : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [rot_zero, ev, rot_two]
    generalize v 0 = b'; generalize v 1 = c'
    change ∑ x, ∑ y, R b' x * R c' y * (∑ u, Δ a u * f u x y - ∑ u, (Δ u x * f a u y + Δ u y * f a x u)) = 0
    have X : ∑ x, ∑ y, R b' x * R c' y * ∑ u, Δ a u * f u x y = ∑ d, g d b' c' * (w d * R d a) := by
      have e1 : ∑ x, ∑ y, R b' x * R c' y * ∑ u, Δ a u * f u x y
          = ∑ u, Δ a u * ∑ x, ∑ y, R b' x * R c' y * f u x y := by
        simp only [mul_sum]; rw [comm3]
        exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      have e2 : ∑ u, Δ a u * ∑ d, g d b' c' * R d u = ∑ d, g d b' c' * ∑ u, R d u * Δ a u := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
      rw [e1, sum_congr rfl fun u _ => by rw [← hH b' c' u], e2]
      exact sum_congr rfl fun d _ => by rw [hΔ]
    have Y : ∑ x, ∑ y, R b' x * R c' y * ∑ u, Δ u x * f a u y = w b' * ∑ d, g d b' c' * R d a := by
      have e1 : ∑ x, ∑ y, R b' x * R c' y * ∑ u, Δ u x * f a u y
          = ∑ u, ∑ y, (∑ x, R b' x * Δ u x) * (R c' y * f a u y) := by
        simp only [mul_sum, sum_mul]; rw [comm3]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      rw [e1, hH, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [hΔ]; ring
    have Z : ∑ x, ∑ y, R b' x * R c' y * ∑ u, Δ u y * f a x u = w c' * ∑ d, g d b' c' * R d a := by
      have e1 : ∑ x, ∑ y, R b' x * R c' y * ∑ u, Δ u y * f a x u
          = ∑ x, ∑ u, (∑ y, R c' y * Δ u y) * (R b' x * f a x u) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      rw [e1, hH, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [hΔ]; ring
    have W := hw (fun d => R d a) b' c'
    have W' : ∑ d, g d b' c' * ((w d - w b' - w c') * R d a) = ∑ d, g d b' c' * (w d * R d a)
        - w b' * ∑ d, g d b' c' * R d a - w c' * ∑ d, g d b' c' * R d a := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun d _ => by ring
    simp only [mul_sub, sum_add_distrib, mul_add, sum_sub_distrib]
    rw [X, Y, Z]; linarith
  have := rot_inj h key ![b, c]
  exact sub_eq_zero.1 this

/-- The Killing form is a tensor. -/
theorem kill_gl (h : Inv R P) (hH : Hom f g R) (a b) : kill g a b = ∑ x, ∑ y, R a x * R b y * kill f x y := by
  obtain ⟨B, hB⟩ : ∃ B : Fin n → Fin n → Fin n → ℝ, ∀ b x z, B b x z = ∑ y, R b y * f x y z := ⟨_, fun _ _ _ => rfl⟩
  have hH' : ∀ b c x, ∑ a, g a b c * R a x = ∑ z, R c z * B b x z := by
    intro b c x
    rw [hH, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [hB, mul_sum]; exact sum_congr rfl fun y _ => by ring
  have e1 : ∀ a b c, g a b c = ∑ x, ∑ z, P x a * (R c z * B b x z) := by
    intro a b c
    simp only [← mul_sum, ← hH']
    simp only [mul_sum]; rw [sum_comm]
    have : ∀ d, ∑ x, P x a * (g d b c * R d x) = (if d = a then 1 else 0) * g d b c := by
      intro d; rw [← h.l, sum_mul]; exact sum_congr rfl fun x _ => by ring
    simp [this]
  have e2 : ∀ b z x, ∑ a, P x a * ∑ c, g c b a * R c z = B b z x := by
    intro b z x
    simp only [hH', mul_sum]; rw [sum_comm]
    have : ∀ d, ∑ a, P x a * (R a d * B b z d) = (if x = d then 1 else 0) * B b z d := by
      intro d; rw [← h.r, sum_mul]; exact sum_congr rfl fun a _ => by ring
    simp [this]
  have e3 : kill g a b = ∑ x, ∑ z, B a x z * ∑ d, P x d * ∑ c, g c b d * R c z := by
    unfold kill
    rw [sum_congr rfl fun d _ => sum_congr rfl fun c _ => by rw [e1 d a c]]
    simp only [mul_sum, sum_mul]
    refine (p23 _).trans ((p12 _).trans ((p34 _).trans ((p23 _).trans ?_)))
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun d _ => sum_congr rfl fun c _ => by ring
  rw [e3]
  simp only [e2]
  unfold kill
  simp only [hB, mul_sum, sum_mul]
  refine (p34 _).trans ((p23 _).trans ((p12 _).trans ((p34 _).trans ((p23 _).trans ?_))))
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun d _ => sum_congr rfl fun c _ => by ring

theorem kill_symm (x y) : kill f x y = kill f y x := by
  unfold kill; rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => mul_comm _ _

/-- Alternating forms are equal if they agree on increasing indices. -/
theorem Alt.sorted {A B : Ten n q} (hA : Alt A) (hB : Alt B) (h : ∀ v, StrictMono v → A v = B v) (v) : A v = B v := by
  by_cases hv : Function.Injective v
  · have hs : StrictMono (v ∘ Tuple.sort v) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Equiv.injective _))
    have e := h _ hs
    rw [hA, hB] at e
    have := sg_mul_self (Tuple.sort v)
    linear_combination (sg (Tuple.sort v)) * e - (A v - B v) * this
  · have : ∃ i j, v i = v j ∧ i ≠ j := by
      unfold Function.Injective at hv; push Not at hv; exact hv
    obtain ⟨i, j, e, hij⟩ := this
    rw [hA.eq_zero hij e, hB.eq_zero hij e]

/-- A square matrix without kernel has an inverse. -/
theorem exists_inv {k : ℕ} {R : Fin (k + 1) → Fin (k + 1) → ℝ}
    (h : ∀ Y : Fin (k + 1) → ℝ, (∀ b, ∑ x, R b x * Y x = 0) → ∀ x, Y x = 0) : ∃ P, Inv R P := by
  have h1 : ∀ a, ∃ Z : Fin (k + 1) → ℝ, ∀ b, ∑ x, R b x * Z x = if b = a then 1 else 0 := by
    intro a
    obtain ⟨Y, ⟨x0, hx0⟩, hY⟩ := exists_zero k (k + 1) (Nat.lt_succ_self k) (fun i => R (a.succAbove i))
    have ha : ∑ x, R a x * Y x ≠ 0 := by
      intro h0
      refine hx0 (h Y (fun b => ?_) x0)
      by_cases hb : b = a
      · rw [hb]; exact h0
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
        exact hY i
    refine ⟨fun x => (∑ x, R a x * Y x)⁻¹ * Y x, fun b => ?_⟩
    have e : ∑ x, R b x * ((∑ x, R a x * Y x)⁻¹ * Y x) = (∑ x, R a x * Y x)⁻¹ * ∑ x, R b x * Y x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [e]
    by_cases hb : b = a
    · rw [hb, if_pos rfl, inv_mul_cancel₀ ha]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
      rw [hY i, if_neg hb, mul_zero]
  choose Z hZ using h1
  refine ⟨fun x a => Z a x, fun a b => hZ b a, fun x y => ?_⟩
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of R
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun x a => Z a x
  have g1 : M * N = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.one_apply]; exact hZ j i
  have g3 : M.det * N.det = 1 := by rw [← Matrix.det_mul, g1, Matrix.det_one]
  have g4 : N * M = 1 := by
    have e : M.adjugate = M.det • N := by
      rw [← Matrix.mul_one M.adjugate, ← g1, ← Matrix.mul_assoc, Matrix.adjugate_mul,
        Matrix.smul_mul, Matrix.one_mul]
    have := Matrix.adjugate_mul M
    rw [e, Matrix.smul_mul] at this
    exact smul_right_injective _ (left_ne_zero_of_mul_eq_one g3) this
  have g2 := congrFun (congrFun g4 x) y
  simp only [Matrix.mul_apply, Matrix.one_apply] at g2
  exact g2

/-! Diagonalisation of a symmetric 3 x 3 matrix by congruence. -/

/-- `B` is diagonal in some basis. -/
def Dg (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∃ (S T : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ),
  S * T = 1 ∧ T * S = 1 ∧ S * B * S.transpose = !![x, 0, 0; 0, y, 0; 0, 0, z]

theorem Dg.step {B B' U V : Matrix (Fin 3) (Fin 3) ℝ} (h : U * V = 1) (h' : V * U = 1)
    (e : U * B * U.transpose = B') (hd : Dg B') : Dg B := by
  obtain ⟨S, T, x, y, z, h1, h2, h3⟩ := hd
  refine ⟨S * U, V * T, x, y, z, ?_, ?_, ?_⟩
  · rw [show S * U * (V * T) = S * (U * V) * T by simp only [Matrix.mul_assoc], h, Matrix.mul_one, h1]
  · rw [show V * T * (S * U) = V * (T * S) * U by simp only [Matrix.mul_assoc], h2, Matrix.mul_one, h']
  · rw [← h3, ← e, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

local macro "mat3" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> (try ring)))

theorem Dg.c0 (a d e f : ℝ) : Dg !![a, 0, 0; 0, d, e; 0, e, f] := by
  by_cases hd : d = 0
  · by_cases hf : f = 0
    · subst hd hf
      refine ⟨!![1, 0, 0; 0, 1, 1; 0, 1, -1], !![1, 0, 0; 0, 1/2, 1/2; 0, 1/2, -(1/2)], a, 2 * e, -(2 * e), ?_, ?_, ?_⟩ <;> mat3
    · subst hd
      refine ⟨!![1, 0, 0; 0, 1, -(e/f); 0, 0, 1], !![1, 0, 0; 0, 1, e/f; 0, 0, 1], a, -(e*e/f), f, ?_, ?_, ?_⟩ <;> mat3
  · refine ⟨!![1, 0, 0; 0, 1, 0; 0, -(e/d), 1], !![1, 0, 0; 0, 1, 0; 0, e/d, 1], a, d, f - e*e/d, ?_, ?_, ?_⟩ <;> mat3

theorem Dg.c1 {a : ℝ} (ha : a ≠ 0) (b c d e f : ℝ) : Dg !![a, b, c; b, d, e; c, e, f] := by
  refine Dg.step (U := !![1, 0, 0; -(b/a), 1, 0; -(c/a), 0, 1]) (V := !![1, 0, 0; b/a, 1, 0; c/a, 0, 1])
    (B' := !![a, 0, 0; 0, d - b*b/a, e - b*c/a; 0, e - b*c/a, f - c*c/a]) ?_ ?_ ?_ (Dg.c0 _ _ _ _) <;> mat3

theorem Dg.all (a b c d e f : ℝ) : Dg !![a, b, c; b, d, e; c, e, f] := by
  by_cases ha : a = 0
  · by_cases h1 : ∃ t : ℝ, a + 2*t*b + t*t*d ≠ 0
    · obtain ⟨t, ht⟩ := h1
      refine Dg.step (U := !![1, t, 0; 0, 1, 0; 0, 0, 1]) (V := !![1, -t, 0; 0, 1, 0; 0, 0, 1])
        (B' := !![a + 2*t*b + t*t*d, b + t*d, c + t*e; b + t*d, d, e; c + t*e, e, f]) ?_ ?_ ?_ (Dg.c1 ht _ _ _ _ _) <;> mat3
    · by_cases h2 : ∃ t : ℝ, a + 2*t*c + t*t*f ≠ 0
      · obtain ⟨t, ht⟩ := h2
        refine Dg.step (U := !![1, 0, t; 0, 1, 0; 0, 0, 1]) (V := !![1, 0, -t; 0, 1, 0; 0, 0, 1])
          (B' := !![a + 2*t*c + t*t*f, b + t*e, c + t*f; b + t*e, d, e; c + t*f, e, f]) ?_ ?_ ?_ (Dg.c1 ht _ _ _ _ _) <;> mat3
      · push Not at h1 h2
        have hb : b = 0 := by linarith [h1 1, h1 (-1)]
        have hc : c = 0 := by linarith [h2 1, h2 (-1)]
        rw [hb, hc]; exact Dg.c0 a d e f
  · exact Dg.c1 ha b c d e f

/-- A symmetric bilinear form on `ℝ³` has an orthogonal basis. -/
theorem diag3 {B : Fin 3 → Fin 3 → ℝ} (hB : ∀ i j, B i j = B j i) :
    ∃ S T, Inv S T ∧ ∀ i j, i ≠ j → ∑ a, ∑ b, S i a * S j b * B a b = 0 := by
  have e : !![B 0 0, B 0 1, B 0 2; B 0 1, B 1 1, B 1 2; B 0 2, B 1 2, B 2 2] = Matrix.of B := by
    ext i j; fin_cases i <;> fin_cases j
    exacts [rfl, rfl, rfl, hB 0 1, rfl, rfl, hB 0 2, hB 1 2, rfl]
  have d := Dg.all (B 0 0) (B 0 1) (B 0 2) (B 1 1) (B 1 2) (B 2 2)
  rw [e] at d
  obtain ⟨S, T, x, y, z, h1, h2, h3⟩ := d
  refine ⟨S, T, ⟨fun a b => ?_, fun a b => ?_⟩, fun i j hij => ?_⟩
  · have := congrFun (congrFun h1 a) b
    simp only [Matrix.mul_apply, Matrix.one_apply] at this; exact this
  · have := congrFun (congrFun h2 a) b
    simp only [Matrix.mul_apply, Matrix.one_apply] at this; exact this
  · have h := congrFun (congrFun h3 i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_mul] at h
    have z0 : !![x, 0, 0; 0, y, 0; 0, 0, z] i j = 0 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
    calc ∑ a, ∑ b, S i a * S j b * B a b = ∑ b, ∑ a, S i a * S j b * B a b := sum_comm
      _ = ∑ b, ∑ a, S i a * B a b * S j b := sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
      _ = 0 := h.trans z0

end QGdS
#print axioms QGdS.dext_gl
#print axioms QGdS.isDer_gl
#print axioms QGdS.kill_gl
#print axioms QGdS.exists_inv
#print axioms QGdS.diag3
