import QGdSFourA
import QGdSFrame

/-! # One set of O4-planes: Step 2, the frames adapted to `A` and `F₂` (planes along `e_0`) -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

/-- First vector of the standard frame. -/
def e0 : Fin 6 → ℝ := fun b => if b = 0 then 1 else 0

theorem frame3 (x y : Fin 6 → ℝ) (hx : x 0 = 0) (hy : y 0 = 0) (hxx : ∑ a, x a * x a = 1)
    (hyy : ∑ a, y a * y a = 1) (hxy : ∑ a, x a * y a = 0) :
    ∃ R : Fin 6 → Fin 6 → ℝ, Orth R ∧ R 0 = e0 ∧ R 1 = x ∧ R 2 = y := by
  have hyx : ∑ a, y a * x a = 0 := by rw [← hxy]; exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨R, hR, h⟩ := exists_orth {0, 1, 2} (fun i => if i = 0 then e0 else if i = 1 then x else y)
    (by
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        simp [e0, hx, hy, hxx, hyy, hxy, hyx])
  exact ⟨R, hR, by simpa using h 0 (by simp), by simpa using h 1 (by simp),
    by simpa using h 2 (by simp)⟩

theorem frame4 (x y z : Fin 6 → ℝ) (hx : x 0 = 0) (hy : y 0 = 0) (hz : z 0 = 0)
    (hxx : ∑ a, x a * x a = 1) (hyy : ∑ a, y a * y a = 1) (hzz : ∑ a, z a * z a = 1)
    (hxy : ∑ a, x a * y a = 0) (hxz : ∑ a, x a * z a = 0) (hyz : ∑ a, y a * z a = 0) :
    ∃ R : Fin 6 → Fin 6 → ℝ, Orth R ∧ R 0 = e0 ∧ R 1 = x ∧ R 2 = y ∧ R 3 = z := by
  have hyx : ∑ a, y a * x a = 0 := by rw [← hxy]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have hzx : ∑ a, z a * x a = 0 := by rw [← hxz]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have hzy : ∑ a, z a * y a = 0 := by rw [← hyz]; exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨R, hR, h⟩ := exists_orth {0, 1, 2, 3}
    (fun i => if i = 0 then e0 else if i = 1 then x else if i = 2 then y else z)
    (by
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        simp [e0, hx, hy, hz, hxx, hyy, hzz, hxy, hyx, hxz, hzx, hyz, hzy])
  exact ⟨R, hR, by simpa using h 0 (by simp), by simpa using h 1 (by simp),
    by simpa using h 2 (by simp), by simpa using h 3 (by simp)⟩

theorem unit_of {x : Fin 6 → ℝ} {S : ℝ} (hS : ∑ a, x a * x a = S) (h : 0 < S) :
    ∑ a, x a / Real.sqrt S * (x a / Real.sqrt S) = 1 := by
  simp_rw [div_mul_div_comm, Real.mul_self_sqrt h.le]
  rw [← sum_div, hS, div_self h.ne']

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

theorem rotf_0 {R : Fin 6 → Fin 6 → ℝ} (h0 : R 0 = e0) (i j) :
    rotf R f 0 i j = ∑ z, R j z * ∑ y, R i y * f 0 y z := by
  rw [rotf_apply, h0]
  have : ∀ x y z, e0 x * R i y * R j z * f x y z
      = if x = 0 then R i y * R j z * f x y z else 0 := by
    intro x y z; unfold e0; split_ifs <;> ring
  simp only [this, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

theorem rotf_1 {R : Fin 6 → Fin 6 → ℝ} (h0 : R 0 = e0) (i j) :
    rotf R f i 0 j = ∑ z, R j z * ∑ x, R i x * f x 0 z := by
  rw [rotf_apply, h0]
  have : ∀ x y z, R i x * e0 y * R j z * f x y z
      = if y = 0 then R i x * R j z * f x y z else 0 := by
    intro x y z; unfold e0; split_ifs <;> ring
  simp only [this, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- `A` lives in the plane `(e_1, e_2)`. -/
def NF1 (f : Fin 6 → Fin 6 → Fin 6 → ℝ) : Prop := ∀ i j, i ≠ 1 → i ≠ 2 → f 0 i j = 0

namespace Sys4
variable (s : Sys4 0 f H F J Λ t)
include s

theorem exists_nf1 (hL : 0 < Λ) (hN : ∃ a b, f a 0 b ≠ 0) :
    ∃ R : Fin 6 → Fin 6 → ℝ, Orth R ∧ R 0 = e0 ∧ NF1 (rotf R f) := by
  obtain ⟨q, p, hqp⟩ := s.A_ne hL
  have an := s.E.anti 0
  set a : Fin 6 → ℝ := fun i => f 0 i p with ha
  set b : Fin 6 → ℝ := fun i => ∑ j, f 0 i j * a j with hb
  have hS : 0 < ∑ i, a i * a i :=
    sum_pos' (fun _ _ => mul_self_nonneg _) ⟨q, mem_univ _, mul_self_pos.2 hqp⟩
  have h1 : ∀ i j, f 0 i j * ∑ m, a m * a m = -(a i * b j - a j * b i) := by
    intro i j
    simp only [hb, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun m _ => ?_
    have := s.plucker hN i j m p
    simp only [ha]; linear_combination f 0 m p * this
  have h2 : ∑ i, a i * b i = 0 := by
    have e : ∑ i, a i * b i = ∑ i, ∑ j, a i * f 0 i j * a j := by
      simp only [hb, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e' : ∑ i, ∑ j, a i * f 0 i j * a j = -∑ i, ∑ j, a i * f 0 i j * a j := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [an j i]; ring
    rw [e]; linarith
  have hS' : 0 < ∑ i, b i * b i := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun h => ?_
    have z : ∀ i, b i = 0 := fun i => mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h.symm i (mem_univ _))
    have := h1 q p
    rw [z, z] at this; simp at this
    exact this.elim hqp fun h => hS.ne' h
  have a0 : a 0 = 0 := s.fkkx p
  have b0 : b 0 = 0 := by simp [hb, s.fkkx]
  obtain ⟨R, hR, r0, r1, r2⟩ := frame3 (fun c => a c / Real.sqrt (∑ i, a i * a i))
    (fun c => b c / Real.sqrt (∑ i, b i * b i)) (by simp [a0]) (by simp [b0]) (unit_of rfl hS)
    (unit_of rfl hS') (by simp_rw [div_mul_div_comm]; rw [← sum_div, h2, zero_div])
  refine ⟨R, hR, r0, fun i j hi1 hi2 => ?_⟩
  have p1 : ∑ y, R i y * a y = 0 := by
    have := hR.row i 1
    rw [r1, if_neg hi1] at this
    simp_rw [mul_div_assoc'] at this
    rw [← sum_div, div_eq_zero_iff] at this
    exact this.resolve_right (Real.sqrt_pos.2 hS).ne'
  have p2 : ∑ y, R i y * b y = 0 := by
    have := hR.row i 2
    rw [r2, if_neg hi2] at this
    simp_rw [mul_div_assoc'] at this
    rw [← sum_div, div_eq_zero_iff] at this
    exact this.resolve_right (Real.sqrt_pos.2 hS').ne'
  rw [rotf_0 r0]
  refine sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
  refine (mul_eq_zero.1 ?_).resolve_right hS.ne'
  calc (∑ y, R i y * f 0 y z) * ∑ m, a m * a m
      = -((∑ y, R i y * a y) * b z) + a z * ∑ y, R i y * b y := by
        rw [sum_mul, sum_mul, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_assoc, h1]; ring
    _ = 0 := by rw [p1, p2]; ring

variable (h : NF1 f)
include h

theorem A12 (hL : 0 < Λ) : f 0 1 2 ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := s.A_ne hL
  have an := s.E.anti 0
  have ha : a = 1 ∨ a = 2 := by by_contra h'; push Not at h'; exact hab (h a b h'.1 h'.2)
  have hb : b = 1 ∨ b = 2 := by
    by_contra h'; push Not at h'; exact hab (by rw [an, h b a h'.1 h'.2, neg_zero])
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab (s.faa _ _)
  · exact hab h0
  · exact hab (by rw [an, h0, neg_zero])
  · exact hab (s.faa _ _)

/-- `N K = 0`. -/
theorem NK (hL : 0 < Λ) (x z) (h1 : z ≠ 1) (h2 : z ≠ 2) : f x 0 z = 0 := by
  have := s.jacA x 1 2 z
  rw [s.E.anti 0 2 z, h z 2 h1 h2, h z 1 h1 h2] at this
  simp at this; exact this.resolve_left (s.A12 h hL)

/-- Inequality (big) for a frame vector. -/
theorem big (hL : 0 < Λ) (z) (h0 : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    4 * Λ ≤ cip (F 2) (F 2) z z := by
  have z1 : ∀ a c, f a z c = 0 := by
    intro a c
    by_cases ha : a = 0
    · rw [ha]; exact h z c h1 h2
    by_cases hc : c = 0
    · rw [hc, s.fx, s.NK h hL a z h1 h2, neg_zero]
    exact s.f3 ha h0 hc
  have r : 0 ≤ ric f z z := by
    unfold ric; simp only [z1]
    have : 0 ≤ ∑ b, ∑ c, f z b c * f z b c := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_self_nonneg _
    simp; linarith
  have e := s.ein z z
  rw [if_pos rfl, if_neg h0] at e
  linarith [cip_le s.E.altH z, cip_le (s.E.altF 4) z]

/-- Inequality (big) for every unit vector of `K`. -/
theorem bigZ (hL : 0 < Λ) (Z : Fin 6 → ℝ) (h0 : Z 0 = 0) (h1 : Z 1 = 0) (h2 : Z 2 = 0)
    (hZ : ∑ a, Z a * Z a = 1) : 4 * Λ ≤ ∑ c, (∑ a, Z a * F 2 ![a, c]) ^ 2 := by
  obtain ⟨R, hR, r0, r1, r2, r3⟩ := frame4 (fun b => if b = 1 then 1 else 0)
    (fun b => if b = 2 then 1 else 0) Z (by simp) (by simp) h0 (by simp) (by simp) hZ
    (by simp) (by simp [h1]) (by simp [h2])
  have s' := s.rotate hR (k' := 0) (fun b => by rw [r0]; rfl)
  have h' : NF1 (rotf R f) := by
    intro i j hi1 hi2
    have p1 : R i 1 = 0 := by have := hR.row i 1; rw [r1, if_neg hi1] at this; simpa using this
    have p2 : R i 2 = 0 := by have := hR.row i 2; rw [r2, if_neg hi2] at this; simpa using this
    rw [rotf_0 r0]
    refine sum_eq_zero fun z _ => mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
    by_cases y1 : y = 1
    · rw [y1, p1, zero_mul]
    by_cases y2 : y = 2
    · rw [y2, p2, zero_mul]
    rw [h y z y1 y2, mul_zero]
  have b := s'.big h' hL 3 (by decide) (by decide) (by decide)
  refine b.trans (le_of_eq ?_)
  rw [cip2]
  have : ∀ c', rot R (F 2) ![3, c'] = ∑ c, R c' c * ∑ a, Z a * F 2 ![a, c] := by
    intro c'
    rw [rot_two, r3, sum_comm]
    exact sum_congr rfl fun c _ => by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  simp_rw [this]
  rw [hR.parseval]; exact sum_congr rfl fun c _ => by ring

/-- The frame `e_1 = x`, `e_2 = y`, `e_3 = z₀`. -/
theorem exists_nf2 (hL : 0 < Λ) : ∃ R : Fin 6 → Fin 6 → ℝ, Orth R ∧ R 0 = e0 ∧ NF1 (rotf R f) ∧
    rot R (F 2) ![2, 3] = 0 ∧ rot R (F 2) ![3, 4] = 0 ∧ rot R (F 2) ![3, 5] = 0 := by
  have aW := (s.E.altF 2).two
  have dW : ∀ a, F 2 ![a, a] = 0 := fun a => by linarith [aW a a]
  obtain ⟨Z, Z0, Z1, Z2, ZZ, Z3⟩ : ∃ Z : Fin 6 → ℝ, Z 0 = 0 ∧ Z 1 = 0 ∧ Z 2 = 0 ∧
      ∑ a, Z a * Z a = 1 ∧ ∀ c, c ≠ 1 → c ≠ 2 → ∑ a, Z a * F 2 ![a, c] = 0 := by
    have hc : ∀ c : Fin 6, c ≠ 1 → c ≠ 2 → c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by decide
    by_cases hz : 0 < F 2 ![4, 5] ^ 2 + F 2 ![3, 5] ^ 2 + F 2 ![3, 4] ^ 2
    · refine ⟨fun a => ![0, 0, 0, F 2 ![4, 5], -F 2 ![3, 5], F 2 ![3, 4]] a /
        Real.sqrt (F 2 ![4, 5] ^ 2 + F 2 ![3, 5] ^ 2 + F 2 ![3, 4] ^ 2), by simp, by simp, by simp,
        unit_of (by rw [Fin.sum_univ_six]; simp; ring) hz, fun c h1 h2 => ?_⟩
      simp_rw [div_mul_eq_mul_div]; rw [← sum_div, div_eq_zero_iff]; left
      rw [Fin.sum_univ_six]
      rcases hc c h1 h2 with rfl | rfl | rfl | rfl
      · simp [s.Wk']
      · simp [dW]; rw [aW 4 3, aW 5 3]; ring
      · simp [dW]; rw [aW 5 4]; ring
      · simp [dW]; ring
    · have p1 : F 2 ![4, 5] = 0 := by nlinarith [sq_nonneg (F 2 ![4, 5]), sq_nonneg (F 2 ![3, 5]), sq_nonneg (F 2 ![3, 4])]
      have p2 : F 2 ![3, 5] = 0 := by nlinarith [sq_nonneg (F 2 ![4, 5]), sq_nonneg (F 2 ![3, 5]), sq_nonneg (F 2 ![3, 4])]
      have p3 : F 2 ![3, 4] = 0 := by nlinarith [sq_nonneg (F 2 ![4, 5]), sq_nonneg (F 2 ![3, 5]), sq_nonneg (F 2 ![3, 4])]
      refine ⟨fun a => if a = 3 then 1 else 0, by simp, by simp, by simp, by simp, fun c h1 h2 => ?_⟩
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      rcases hc c h1 h2 with rfl | rfl | rfl | rfl
      · exact s.Wk' _
      · exact dW _
      · exact p3
      · exact p2
  set g : Fin 6 → ℝ := fun c => ∑ a, Z a * F 2 ![a, c] with hg
  have hb := s.bigZ h hL Z Z0 Z1 Z2 ZZ
  have hG : 0 < g 1 ^ 2 + g 2 ^ 2 := by
    have : ∑ c, (∑ a, Z a * F 2 ![a, c]) ^ 2 = g 1 ^ 2 + g 2 ^ 2 := by
      rw [Fin.sum_univ_six, Z3 0 (by decide) (by decide), Z3 3 (by decide) (by decide),
        Z3 4 (by decide) (by decide), Z3 5 (by decide) (by decide)]; ring
    linarith
  set r := Real.sqrt (g 1 ^ 2 + g 2 ^ 2) with hr
  have r0 : r ≠ 0 := (Real.sqrt_pos.2 hG).ne'
  obtain ⟨R, hR, R0, R1, R2, R3⟩ := frame4 (fun a => ![0, g 1, g 2, 0, 0, 0] a / r)
    (fun a => ![0, -g 2, g 1, 0, 0, 0] a / r) Z (by simp) (by simp) Z0
    (unit_of (by rw [Fin.sum_univ_six]; simp; ring) hG)
    (unit_of (by rw [Fin.sum_univ_six]; simp; ring) hG) ZZ
    (by rw [Fin.sum_univ_six]; simp; ring) (by rw [Fin.sum_univ_six]; simp [Z0, Z1, Z2])
    (by rw [Fin.sum_univ_six]; simp [Z0, Z1, Z2])
  have q : ∀ i, i ≠ 1 → i ≠ 2 → R i 1 = 0 ∧ R i 2 = 0 := by
    intro i h1 h2
    have e1 := hR.row i 1; have e2 := hR.row i 2
    rw [R1, if_neg h1, Fin.sum_univ_six] at e1; rw [R2, if_neg h2, Fin.sum_univ_six] at e2
    simp at e1 e2
    field_simp at e1 e2
    constructor
    · refine (mul_eq_zero.1 (?_ : R i 1 * (g 1 ^ 2 + g 2 ^ 2) = 0)).resolve_right hG.ne'
      linear_combination g 1 * e1 - g 2 * e2
    · refine (mul_eq_zero.1 (?_ : R i 2 * (g 1 ^ 2 + g 2 ^ 2) = 0)).resolve_right hG.ne'
      linear_combination g 2 * e1 + g 1 * e2
  have w3 : ∀ b, rot R (F 2) ![3, b] = R b 1 * g 1 + R b 2 * g 2 := by
    intro b
    have : rot R (F 2) ![3, b] = ∑ c, R b c * g c := by
      rw [rot_two, R3, sum_comm]
      exact sum_congr rfl fun c _ => by
        rw [hg, mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [this, Fin.sum_univ_six]
    simp only [hg, Z3 0 (by decide) (by decide), Z3 3 (by decide) (by decide),
        Z3 4 (by decide) (by decide), Z3 5 (by decide) (by decide)]; ring
  refine ⟨R, hR, R0, fun i j h1 h2 => ?_, ?_, ?_, ?_⟩
  · rw [rotf_0 R0]
    refine sum_eq_zero fun z _ => mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
    by_cases y1 : y = 1
    · rw [y1, (q i h1 h2).1, zero_mul]
    by_cases y2 : y = 2
    · rw [y2, (q i h1 h2).2, zero_mul]
    rw [h y z y1 y2, mul_zero]
  · rw [((s.E.altF 2).rot (R := R)).two, w3, R2]; simp; ring
  · rw [w3, (q 4 (by decide) (by decide)).1, (q 4 (by decide) (by decide)).2]; ring
  · rw [w3, (q 5 (by decide) (by decide)).1, (q 5 (by decide) (by decide)).2]; ring

/-- End of Step 2: `N` has only the column `N e_1`, orthogonal to `e_1`. -/
theorem N_col (hL : 0 < Λ) (w23 : F 2 ![2, 3] = 0) (w34 : F 2 ![3, 4] = 0) (w35 : F 2 ![3, 5] = 0) :
    (∀ i j, j ≠ 1 → f i 0 j = 0) ∧ f 1 0 1 = 0 := by
  have aW := (s.E.altF 2).two
  have dW : ∀ a, F 2 ![a, a] = 0 := fun a => by linarith [aW a a]
  have w13 : F 2 ![1, 3] ≠ 0 := by
    intro h0
    have := s.big h hL 3 (by decide) (by decide) (by decide)
    rw [cip2, Fin.sum_univ_six, s.Wk', aW 3 1, aW 3 2, h0, w23, w34, w35, dW] at this
    simp at this; linarith
  have w45 : F 2 ![4, 5] ≠ 0 := by
    intro h0
    obtain ⟨Z, ZZ, hZ⟩ := exists_unit_perp (n := 6) (k := 5) (by norm_num)
      ![e0, fun b => if b = 1 then 1 else 0, fun b => if b = 2 then 1 else 0,
        fun b => F 2 ![b, 1], fun b => F 2 ![b, 2]]
    have z0 : Z 0 = 0 := by simpa [e0] using hZ 0
    have z1 : Z 1 = 0 := by simpa using hZ 1
    have z2 : Z 2 = 0 := by simpa using hZ 2
    have z3 : ∑ a, Z a * F 2 ![a, 1] = 0 := by simpa [mul_comm] using hZ 3
    have z4 : ∑ a, Z a * F 2 ![a, 2] = 0 := by simpa [mul_comm] using hZ 4
    have := s.bigZ h hL Z z0 z1 z2 (by simpa [sq] using ZZ)
    rw [Fin.sum_univ_six, z3, z4] at this
    simp only [Fin.sum_univ_six, z0, z1, z2, dW, w34, w35, h0, aW 4 3, aW 5 3, aW 5 4, s.Wk'] at this
    norm_num at this; linarith
  have d : ∀ i j, ∑ u, (f u 0 i * F 2 ![u, j] - f u 0 j * F 2 ![u, i]) = 0 := by
    intro i j
    have h2 := s.E.bi2 ![0, i, j]
    rw [s.J3, s.F0, wedge_zero, dext_two s.E.anti] at h2
    simp only [Pi.zero_apply, sub_zero, neg_eq_zero] at h2
    rw [← h2]; refine sum_congr rfl fun u _ => ?_
    rw [s.Wk', s.fx u j]; ring
  have K := s.NK h hL
  have z0 : ∀ j, j ≠ 1 → j ≠ 2 → ∀ u, f u 0 j = 0 := fun j a b u => K u j a b
  have g0 : ∀ j, f 0 0 j = 0 := s.fkkx
  have d13 := d 1 3; have d23 := d 2 3; have d24 := d 2 4; have d25 := d 2 5
  have d14 := d 1 4; have d15 := d 1 5; have d12 := d 1 2
  simp only [Fin.sum_univ_six, z0 3 (by decide) (by decide), z0 4 (by decide) (by decide),
    z0 5 (by decide) (by decide), g0, dW, w34, w35, w23, aW 4 3, aW 5 3, aW 5 4, aW 3 2, aW 3 1,
    aW 4 1, aW 5 1, aW 2 1, aW 4 2, aW 5 2, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
    neg_zero] at d13 d23 d24 d25 d14 d15 d12
  have n11 : f 1 0 1 = 0 := (mul_eq_zero.1 d13).resolve_right w13
  have n12 : f 1 0 2 = 0 := (mul_eq_zero.1 d23).resolve_right w13
  have n22 : f 2 0 2 = 0 := by
    have := s.E.unim 0
    rw [Fin.sum_univ_six, s.fx 1, s.fx 2, s.fx 3, s.fx 4, s.fx 5, n11, s.fkk,
      K 3 3 (by decide) (by decide), K 4 4 (by decide) (by decide), K 5 5 (by decide) (by decide)] at this
    linarith
  rw [n12, n22] at d24 d25
  have n52 : f 5 0 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : f 5 0 2 * F 2 ![4, 5] = 0)).resolve_right w45; linarith
  have n42 : f 4 0 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : f 4 0 2 * F 2 ![4, 5] = 0)).resolve_right w45; linarith
  rw [n11] at d14 d15 d12
  rw [n22, n42, n52] at d12
  have n32 : f 3 0 2 = 0 := by
    have : f 3 0 2 * (F 2 ![1, 3] * F 2 ![4, 5]) = 0 := by
      linear_combination F 2 ![4, 5] * d12 - F 2 ![2, 5] * d14 + F 2 ![2, 4] * d15
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero w13 w45)
  refine ⟨fun i j hj => ?_, n11⟩
  by_cases h2 : j = 2
  · subst h2
    have : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    rcases this i with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [g0 _, n12, n22, n32, n42, n52]
  · exact K i j hj h2

omit h in
/-- The frame of (red): `[E, x] = μ m`. -/
theorem exists_nf3 (h : NF1 f) (hN : ∃ a b, f a 0 b ≠ 0) (h1 : ∀ i j, j ≠ 1 → f i 0 j = 0)
    (h2 : f 1 0 1 = 0) : ∃ R : Fin 6 → Fin 6 → ℝ, Orth R ∧ R 0 = e0 ∧
      (∀ i j, i ≠ 1 → j ≠ 1 → rotf R f 0 i j = 0) ∧
      (∀ i j, ¬ (i = 2 ∧ j = 1) → rotf R f i 0 j = 0) ∧ rotf R f 2 0 1 ≠ 0 := by
  set v : Fin 6 → ℝ := fun i => f i 0 1 with hv
  have hS : 0 < ∑ i, v i * v i := by
    obtain ⟨a, b, hab⟩ := hN
    have : b = 1 := by by_contra hb; exact hab (h1 a b hb)
    subst this
    exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨a, mem_univ _, mul_self_pos.2 hab⟩
  set r := Real.sqrt (∑ i, v i * v i) with hr
  have r0 : r ≠ 0 := (Real.sqrt_pos.2 hS).ne'
  obtain ⟨R, hR, R0, R1, R2⟩ := frame3 (fun b => if b = 1 then 1 else 0) (fun a => v a / r)
    (by simp) (by simp [hv, s.fkkx]) (by simp) (unit_of rfl hS) (by simp [hv, h2])
  have q1 : ∀ i, R i 1 = if i = 1 then 1 else 0 := by
    intro i; have := hR.row i 1; rw [R1] at this; simpa using this
  have q2 : ∀ i, ∑ x, R i x * v x = if i = 2 then r else 0 := by
    intro i; have := hR.row i 2; rw [R2] at this
    simp_rw [mul_div_assoc'] at this
    rw [← sum_div, div_eq_iff r0] at this
    rw [this]; split_ifs <;> simp
  have e : ∀ i j, rotf R f i 0 j = R j 1 * ∑ x, R i x * v x := by
    intro i j
    rw [rotf_1 R0, sum_eq_single 1]
    · intro z _ hz; simp [h1 _ z hz]
    · simp
  refine ⟨R, hR, R0, fun i j hi hj => ?_, fun i j hij => ?_, ?_⟩
  · rw [rotf_0 R0]
    refine sum_eq_zero fun z _ => ?_
    by_cases hz : z = 1
    · rw [hz, q1, if_neg hj, zero_mul]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
    by_cases hy : y = 1
    · rw [hy, q1, if_neg hi, zero_mul]
    have : f 0 y z = 0 := by
      by_cases y2 : y = 2
      · by_cases z2 : z = 2
        · rw [y2, z2, s.faa]
        · rw [s.E.anti, h z y hz z2, neg_zero]
      · exact h y z hy y2
    rw [this, mul_zero]
  · rw [e, q1, q2]
    by_cases hj : j = 1
    · have : i ≠ 2 := fun hi => hij ⟨hi, hj⟩
      simp [this]
    · simp [hj]
  · rw [e, q1, q2]; simpa using r0

end Sys4
end QGdS
