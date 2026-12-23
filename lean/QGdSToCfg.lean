import QGdSToForm

/-! # The configuration with O4-planes along `e₄` and D6-branes along `e₁ e₂ e₃`

Indices are shifted by one: the paper's `e₁, …, e₆` are `0, …, 5`. Brackets: `[e₁,e₅] = a₁ e₄`, `[e₃,e₅] = a₂ e₄`,
`[e₅,e₆] = a₃ e₄`, `[e₄,e₅] = n₁ e₁ + n₂ e₂`: `e₅` acts on the abelian ideal spanned by the other five vectors.
`H = h₁ e¹²⁵ + h₂ e¹³⁵ + h₃ e¹³⁶ + h₄ e²³⁶ + h₅ e²⁵⁶`, `F₂ = p₁ e¹⁵ + p₂ e¹⁶ + p₃ e²⁵ + p₄ e²⁶ + p₅ e³⁵ + p₆ e³⁶`,
`F₄ = g₁ e¹²³⁴ + g₂ e¹²⁴⁵ + g₃ e¹²⁴⁶ + g₄ e²³⁴⁶`. This file: Lie algebra, Ricci tensor, projections. -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx

/-- The twenty-two real parameters. -/
structure Pt where
  (a₁ a₂ a₃ n₁ n₂ h₁ h₂ h₃ h₄ h₅ p₁ p₂ p₃ p₄ p₅ p₆ g₁ g₂ g₃ g₄ t₄ t₆ : ℝ)

/-- The twenty-two equations, `Λ = 1`. -/
structure Pt.Eqs (p : Pt) : Prop where
  L1 : 4 - p.t₄ - p.t₆ + p.p₁ ^ 2 + p.p₂ ^ 2 + p.p₃ ^ 2 + p.p₄ ^ 2 + p.p₅ ^ 2 + p.p₆ ^ 2 + p.g₁ ^ 2 + p.g₂ ^ 2
    + p.g₃ ^ 2 + p.g₄ ^ 2 = 0
  L2 : p.t₄ + 3 * p.t₆ + 2 * (p.h₁ ^ 2 + p.h₂ ^ 2 + p.h₃ ^ 2 + p.h₄ ^ 2 + p.h₅ ^ 2) - 3 * (p.p₁ ^ 2 + p.p₂ ^ 2
    + p.p₃ ^ 2 + p.p₄ ^ 2 + p.p₅ ^ 2 + p.p₆ ^ 2) - (p.g₁ ^ 2 + p.g₂ ^ 2 + p.g₃ ^ 2 + p.g₄ ^ 2) = 0
  e00 : p.t₄ - p.t₆ - 2 * p.a₁ ^ 2 + 2 * p.n₁ ^ 2 - 2 * p.h₁ ^ 2 - 2 * p.h₂ ^ 2 - 2 * p.h₃ ^ 2 - p.p₁ ^ 2 - p.p₂ ^ 2
    + p.p₃ ^ 2 + p.p₄ ^ 2 + p.p₅ ^ 2 + p.p₆ ^ 2 - p.g₁ ^ 2 - p.g₂ ^ 2 - p.g₃ ^ 2 + p.g₄ ^ 2 = 0
  e01 : p.n₁ * p.n₂ - p.h₃ * p.h₄ - p.p₁ * p.p₃ - p.p₂ * p.p₄ = 0
  e02 : -p.a₁ * p.a₂ - p.p₁ * p.p₅ - p.p₂ * p.p₆ + p.g₃ * p.g₄ = 0
  e05 : p.a₁ * p.a₃ - p.h₁ * p.h₅ + p.g₁ * p.g₄ = 0
  e11 : p.t₄ - p.t₆ + 2 * p.n₂ ^ 2 - 2 * p.h₁ ^ 2 - 2 * p.h₄ ^ 2 - 2 * p.h₅ ^ 2 + p.p₁ ^ 2 + p.p₂ ^ 2 - p.p₃ ^ 2
    - p.p₄ ^ 2 + p.p₅ ^ 2 + p.p₆ ^ 2 - p.g₁ ^ 2 - p.g₂ ^ 2 - p.g₃ ^ 2 - p.g₄ ^ 2 = 0
  e12 : -p.h₁ * p.h₂ - p.p₃ * p.p₅ - p.p₄ * p.p₆ = 0
  e22 : p.t₄ - p.t₆ - 2 * p.a₂ ^ 2 - 2 * p.h₂ ^ 2 - 2 * p.h₃ ^ 2 - 2 * p.h₄ ^ 2 + p.p₁ ^ 2 + p.p₂ ^ 2 + p.p₃ ^ 2
    + p.p₄ ^ 2 - p.p₅ ^ 2 - p.p₆ ^ 2 - p.g₁ ^ 2 + p.g₂ ^ 2 + p.g₃ ^ 2 - p.g₄ ^ 2 = 0
  e24 : -p.h₄ * p.h₅ + p.g₁ * p.g₂ = 0
  e25 : p.a₂ * p.a₃ + p.g₁ * p.g₃ = 0
  e33 : -p.t₄ + p.t₆ + 2 * p.a₁ ^ 2 + 2 * p.a₂ ^ 2 + 2 * p.a₃ ^ 2 - 2 * p.n₁ ^ 2 - 2 * p.n₂ ^ 2 + p.p₁ ^ 2 + p.p₂ ^ 2
    + p.p₃ ^ 2 + p.p₄ ^ 2 + p.p₅ ^ 2 + p.p₆ ^ 2 - p.g₁ ^ 2 - p.g₂ ^ 2 - p.g₃ ^ 2 - p.g₄ ^ 2 = 0
  e44 : p.t₄ + p.t₆ - 2 * p.a₁ ^ 2 - 4 * p.a₁ * p.n₁ - 2 * p.a₂ ^ 2 - 2 * p.a₃ ^ 2 - 2 * p.n₁ ^ 2 - 2 * p.n₂ ^ 2
    - 2 * p.h₁ ^ 2 - 2 * p.h₂ ^ 2 - 2 * p.h₅ ^ 2 - p.p₁ ^ 2 + p.p₂ ^ 2 - p.p₃ ^ 2 + p.p₄ ^ 2 - p.p₅ ^ 2 + p.p₆ ^ 2
    + p.g₁ ^ 2 - p.g₂ ^ 2 + p.g₃ ^ 2 + p.g₄ ^ 2 = 0
  e45 : -p.h₂ * p.h₃ - p.p₁ * p.p₂ - p.p₃ * p.p₄ - p.p₅ * p.p₆ - p.g₂ * p.g₃ = 0
  e55 : p.t₄ + p.t₆ - 2 * p.a₃ ^ 2 - 2 * p.h₃ ^ 2 - 2 * p.h₄ ^ 2 - 2 * p.h₅ ^ 2 + p.p₁ ^ 2 - p.p₂ ^ 2 + p.p₃ ^ 2
    - p.p₄ ^ 2 + p.p₅ ^ 2 - p.p₆ ^ 2 + p.g₁ ^ 2 + p.g₂ ^ 2 - p.g₃ ^ 2 - p.g₄ ^ 2 = 0
  dH : p.n₁ * p.h₃ + p.n₂ * p.h₄ = 0
  bi2 : p.t₆ = -p.n₁ * p.p₂ - p.n₂ * p.p₄
  bi4 : p.t₄ = -p.a₁ * p.g₄ - p.a₂ * p.g₃ + p.a₃ * p.g₁ + p.h₁ * p.p₆ - p.h₂ * p.p₄ + p.h₃ * p.p₃ - p.h₄ * p.p₁
  B03 : p.a₂ * p.h₂ - p.p₃ * p.g₂ - p.p₄ * p.g₃ = 0
  B13 : -p.a₁ * p.h₁ + p.a₃ * p.h₅ + p.p₁ * p.g₂ + p.p₂ * p.g₃ - p.p₆ * p.g₄ = 0
  B23 : -p.a₁ * p.h₂ + p.p₄ * p.g₄ = 0
  C3 : -p.a₁ * p.p₁ - p.a₂ * p.p₅ + p.h₁ * p.g₂ + p.h₄ * p.g₄ = 0

/-! Ordered components; `17 = 2⁰ + 2⁴` stands for the pair `(0, 4)`, and so on. -/

/-- `f 3 x y` -/
def Pt.c3 (p : Pt) (m : ℕ) : ℝ := if m = 17 then p.a₁ else if m = 20 then p.a₂ else if m = 48 then p.a₃ else 0
/-- `f 0 x y` -/
def Pt.c0 (p : Pt) (m : ℕ) : ℝ := if m = 24 then p.n₁ else 0
/-- `f 1 x y` -/
def Pt.c1 (p : Pt) (m : ℕ) : ℝ := if m = 24 then p.n₂ else 0
/-- components of `H` -/
def Pt.cH (p : Pt) (m : ℕ) : ℝ := if m = 19 then p.h₁ else if m = 21 then p.h₂ else if m = 37 then p.h₃ else
  if m = 38 then p.h₄ else if m = 50 then p.h₅ else 0
/-- components of `F₂` -/
def Pt.cF (p : Pt) (m : ℕ) : ℝ := if m = 17 then p.p₁ else if m = 33 then p.p₂ else if m = 18 then p.p₃ else
  if m = 34 then p.p₄ else if m = 20 then p.p₅ else if m = 36 then p.p₆ else 0
/-- components of `F₄` -/
def Pt.cG (p : Pt) (m : ℕ) : ℝ := if m = 15 then p.g₁ else if m = 27 then p.g₂ else if m = 43 then p.g₃ else
  if m = 46 then p.g₄ else 0

/-- structure constants, `[e_x, e_y] = ∑ f z x y e_z` -/
def Pt.f (p : Pt) (z x y : Fin 6) : ℝ :=
  if z = 3 then e2 p.c3 x y else if z = 0 then e2 p.c0 x y else if z = 1 then e2 p.c1 x y else 0

/-- `∑_z f z x y g(z)` -/
def Pt.sf (p : Pt) (x y : Fin 6) (g : Fin 6 → ℝ) : ℝ := e2 p.c3 x y * g 3 + e2 p.c0 x y * g 0 + e2 p.c1 x y * g 1

variable (p : Pt)

theorem sumf (x y : Fin 6) (g : Fin 6 → ℝ) : ∑ z, p.f z x y * g z = p.sf x y g := by
  rw [Fin.sum_univ_six]
  show e2 p.c0 x y * g 0 + e2 p.c1 x y * g 1 + 0 * g 2 + e2 p.c3 x y * g 3 + 0 * g 4 + 0 * g 5 = _
  unfold Pt.sf; ring

theorem s2_anti (a b : ℕ) : s2 b a = -s2 a b := by unfold s2; split_ifs <;> first | omega | rfl
theorem sz_neg (z : ℤ) (x : ℝ) : sz (-z) x = -sz z x := by
  unfold sz; split_ifs <;> first | omega | simp
theorem e2_anti (c : ℕ → ℝ) (a b : Fin 6) : e2 c b a = -e2 c a b := by
  unfold e2; rw [s2_anti, sz_neg, add_comm (2 ^ (b : ℕ))]

theorem f_anti (z x y : Fin 6) : p.f z x y = -p.f z y x := by
  unfold Pt.f; rw [e2_anti p.c3 y x, e2_anti p.c0 y x, e2_anti p.c1 y x]; split_ifs <;> simp

/-! `f z x y = N z x δ_{y4} - N z y δ_{x4}`: `N` is the action of the vector number `4`. -/

/-- `δ_{x4}` -/
def dd (x : Fin 6) : ℝ := if x = 4 then 1 else 0
/-- the matrix of `-ad e₄` on the ideal -/
def Pt.N (p : Pt) : Fin 6 → Fin 6 → ℝ := ![![0, 0, 0, p.n₁, 0, 0], ![0, 0, 0, p.n₂, 0, 0], ![0, 0, 0, 0, 0, 0],
  ![p.a₁, 0, p.a₂, 0, 0, -p.a₃], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]

theorem f_eq (z x y : Fin 6) : p.f z x y = p.N z x * dd y - p.N z y * dd x := by
  have k3 : ∀ x y, e2 p.c3 x y = p.N 3 x * dd y - p.N 3 y * dd x := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [e2, sz, s2, Pt.c3, Pt.N, dd]
  have k0 : ∀ x y, e2 p.c0 x y = p.N 0 x * dd y - p.N 0 y * dd x := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [e2, sz, s2, Pt.c0, Pt.N, dd]
  have k1 : ∀ x y, e2 p.c1 x y = p.N 1 x * dd y - p.N 1 y * dd x := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [e2, sz, s2, Pt.c1, Pt.N, dd]
  have k : ∀ x, p.N 2 x = 0 ∧ p.N 4 x = 0 ∧ p.N 5 x = 0 := by
    intro x; fin_cases x <;> exact ⟨rfl, rfl, rfl⟩
  fin_cases z
  · exact k0 x y
  · exact k1 x y
  · show (0 : ℝ) = p.N 2 x * dd y - p.N 2 y * dd x
    rw [(k x).1, (k y).1]; ring
  · exact k3 x y
  · show (0 : ℝ) = p.N 4 x * dd y - p.N 4 y * dd x
    rw [(k x).2.1, (k y).2.1]; ring
  · show (0 : ℝ) = p.N 5 x * dd y - p.N 5 y * dd x
    rw [(k x).2.2, (k y).2.2]; ring

theorem N_row (x : Fin 6) : p.N 4 x = 0 := by fin_cases x <;> rfl
theorem N_col (x : Fin 6) : p.N x 4 = 0 := by fin_cases x <;> rfl
theorem N_d1 (x y : Fin 6) : p.N x y * dd x = 0 := by
  unfold dd; split_ifs with h
  · rw [h, N_row, zero_mul]
  · rw [mul_zero]
theorem N_d2 (x y : Fin 6) : p.N x y * dd y = 0 := by
  unfold dd; split_ifs with h
  · rw [h, N_col, zero_mul]
  · rw [mul_zero]
theorem dd_sq (x : Fin 6) : dd x * dd x = dd x := by unfold dd; split_ifs <;> simp
theorem dd_sum : ∑ x, dd x = 1 := by unfold dd; simp

theorem f_jac (e x y z : Fin 6) :
    ∑ u, (p.f u x y * p.f e u z + p.f u y z * p.f e u x + p.f u z x * p.f e u y) = 0 := by
  refine sum_eq_zero fun u _ => ?_
  simp only [f_eq]
  linear_combination (-p.N e z * dd y) * N_d1 p u x + (p.N e z * dd x) * N_d1 p u y
    + (-p.N e x * dd z) * N_d1 p u y + (p.N e x * dd y) * N_d1 p u z
    + (-p.N e y * dd x) * N_d1 p u z + (p.N e y * dd z) * N_d1 p u x

theorem f_unim (y : Fin 6) : ∑ x, p.f x x y = 0 := by
  have h : ∀ x, p.f x x y = 0 := by
    intro x
    rw [f_eq, N_d1]
    have : p.N x x = 0 := by fin_cases x <;> rfl
    rw [this]; ring
  simp only [h, sum_const_zero]

/-- The Ricci tensor of the semidirect product of `ℝ⁵` with `ℝ`. -/
theorem ric_eq (x y : Fin 6) : ric p.f x y = 1 / 2 * ∑ a, p.N x a * p.N y a - 1 / 2 * ∑ a, p.N a x * p.N a y
    - 1 / 2 * (∑ a, ∑ c, (p.N a c * p.N c a + p.N a c * p.N a c)) * (dd x * dd y) := by
  have a1 : ∑ a, ∑ c, p.f a x c * p.f c y a = (∑ a, ∑ c, p.N a c * p.N c a) * (dd x * dd y) := by
    simp only [sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [f_eq, f_eq]
    linear_combination (p.N a x * dd a) * N_d1 p c y - (p.N a x * dd y) * N_d1 p c a - (p.N c y * dd x) * N_d1 p a c
  have a2 : ∑ a, ∑ c, p.f a x c * p.f a y c
      = ∑ a, p.N a x * p.N a y + (∑ a, ∑ c, p.N a c * p.N a c) * (dd x * dd y) := by
    have e : ∑ a, p.N a x * p.N a y = ∑ a, ∑ c, p.N a x * p.N a y * dd c :=
      sum_congr rfl fun a _ => by rw [← mul_sum, dd_sum, mul_one]
    rw [e]
    simp only [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [f_eq, f_eq]
    linear_combination (p.N a x * p.N a y) * dd_sq c - (p.N a x * dd y) * N_d2 p a c - (p.N a y * dd x) * N_d2 p a c
  have a3 : ∑ b, ∑ c, p.f x b c * p.f y b c = 2 * ∑ a, p.N x a * p.N y a := by
    have e1 : ∑ a, p.N x a * p.N y a = ∑ a, ∑ c, p.N x a * p.N y a * dd c :=
      sum_congr rfl fun a _ => by rw [← mul_sum, dd_sum, mul_one]
    have e2 : ∑ a, p.N x a * p.N y a = ∑ c, ∑ a, p.N x a * p.N y a * dd c := by rw [e1, sum_comm]
    have : 2 * ∑ a, p.N x a * p.N y a = ∑ b, ∑ c, (p.N x b * p.N y b * dd c + p.N x c * p.N y c * dd b) := by
      simp only [sum_add_distrib]; rw [← e1, ← e2]; ring
    rw [this]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [f_eq, f_eq]
    linear_combination (p.N x b * p.N y b) * dd_sq c + (p.N x c * p.N y c) * dd_sq b
      - (p.N y c * dd c) * N_d2 p x b - (p.N x c * dd c) * N_d2 p y b
  unfold ric
  rw [a1, a2, a3]
  simp only [sum_add_distrib]; ring

/-! The configuration. -/

/-- O4-planes along `e₄` -/
abbrev I₄ : Finset (Fin 6) := {3}
/-- D6-branes along `e₁ e₂ e₃` -/
abbrev I₆ : Finset (Fin 6) := {0, 1, 2}

/-- The configuration, `Λ = 1`. -/
noncomputable def Pt.cfg : Config 6 where
  f := p.f
  H := frm p.cH 3
  F := fun q => if q = 2 then frm p.cF q else if q = 4 then frm p.cG q else 0
  t := fun I => (if I = I₄ then p.t₄ else 0) + (if I = I₆ then p.t₆ else 0)
  ε := fun _ => 1
  O := fun I => I = I₄
  Λ := 1

theorem F_zero {q : ℕ} (h2 : q ≠ 2) (h4 : q ≠ 4) : p.cfg.F q = 0 := by
  show (if q = 2 then frm p.cF q else if q = 4 then frm p.cG q else 0) = 0
  rw [if_neg h2, if_neg h4]
theorem F_two : p.cfg.F 2 = frm p.cF 2 := rfl
theorem F_four : p.cfg.F 4 = frm p.cG 4 := rfl

theorem F_alt (q : ℕ) : Alt (p.cfg.F q) := by
  show Alt (if q = 2 then frm p.cF q else if q = 4 then frm p.cG q else 0)
  split_ifs
  · exact frm_alt _ _
  · exact frm_alt _ _
  · intro v σ; simp

theorem sum_t (g : Finset (Fin 6) → ℝ) : ∑ I, p.cfg.t I * g I = p.t₄ * g I₄ + p.t₆ * g I₆ := by
  show ∑ I, ((if I = I₄ then p.t₄ else 0) + (if I = I₆ then p.t₆ else 0)) * g I = _
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem src_eq (k : ℕ) (v) : p.cfg.src k v = p.t₄ * perpVol I₄ k v + p.t₆ * perpVol I₆ k v := by
  rw [← sum_t p (fun I => perpVol I k v)]
  show ∑ I, (1 : ℝ) * p.cfg.t I * perpVol I k v = _
  simp only [one_mul]

/-! The O-plane projections. -/

theorem projf (I : Finset (Fin 6)) (hI : p.cfg.O I) (z x y : Fin 6) (h : Odd (legs I ![z, x, y])) :
    p.cfg.f z x y = 0 := by
  have e : I = I₄ := hI
  subst e
  have k : ∀ z x y : Fin 6, Odd (legs I₄ ![z, x, y]) → (z = 3 → s2 x y = 0 ∨ (2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 17 ∧
      2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 20 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 48)) ∧
      ((z = 0 ∨ z = 1) → s2 x y = 0 ∨ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 24) := by decide +kernel
  have z0 : ∀ c : ℕ → ℝ, s2 x y = 0 ∨ c (2 ^ (x : ℕ) + 2 ^ (y : ℕ)) = 0 → e2 c x y = 0 := by
    rintro c (h | h)
    · unfold e2; rw [h]; simp [sz]
    · unfold e2; rw [h]; simp [sz]
  obtain ⟨k1, k2⟩ := k z x y h
  show (if z = 3 then e2 p.c3 x y else if z = 0 then e2 p.c0 x y else if z = 1 then e2 p.c1 x y else 0) = 0
  split_ifs with h3 h0 h1
  · refine z0 _ ((k1 h3).imp_right fun ⟨a, b, c⟩ => ?_)
    unfold Pt.c3; rw [if_neg a, if_neg b, if_neg c]
  · refine z0 _ ((k2 (Or.inl h0)).imp_right fun a => ?_)
    unfold Pt.c0; rw [if_neg a]
  · refine z0 _ ((k2 (Or.inr h1)).imp_right fun a => ?_)
    unfold Pt.c1; rw [if_neg a]
  · rfl

theorem projH (I : Finset (Fin 6)) (hI : p.cfg.O I) (v : Fin 3 → Fin 6) (h : Even (legs I v)) :
    p.cfg.H v = 0 := by
  have e : I = I₄ := hI
  subst e
  have k : ∀ x y z : Fin 6, Even (legs I₄ ![x, y, z]) → s2 x y * s2 x z * s2 y z = 0 ∨
      (2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ≠ 19 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ≠ 21 ∧
      2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ≠ 37 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ≠ 38 ∧
      2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ≠ 50) := by decide +kernel
  have ev : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [ev] at h ⊢
  show frm p.cH 3 ![v 0, v 1, v 2] = 0
  rw [frm_three]; unfold e3
  rcases k _ _ _ h with h | ⟨a, b, c, d, e⟩
  · rw [h]; simp [sz]
  · unfold Pt.cH; rw [if_neg a, if_neg b, if_neg c, if_neg d, if_neg e]; simp [sz]

theorem projF (I : Finset (Fin 6)) (hI : p.cfg.O I) (q : ℕ) (v : Fin q → Fin 6) (j : ℤ)
    (hq : (q : ℤ) = (Iᶜ).card - 1 - 2 * j) (h : Odd ((legs I v : ℤ) + (Iᶜ).card + j)) :
    p.cfg.F q v = 0 := by
  have e : I = I₄ := hI
  subst e
  have c5 : (I₄ᶜ).card = 5 := by decide
  rw [c5] at hq h
  by_cases h2 : q = 2
  · subst h2
    have ev : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have k : ∀ x y : Fin 6, Odd (legs I₄ ![x, y]) → s2 x y = 0 ∨
      (2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 17 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 33 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 18 ∧
      2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 34 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 20 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ≠ 36) := by
      decide +kernel
    have o : Odd (legs I₄ v) := by
      rw [Int.odd_iff] at h; rw [Nat.odd_iff]; push_cast at hq h; omega
    rw [ev] at o ⊢
    show frm p.cF 2 ![v 0, v 1] = 0
    rw [frm_two]; unfold e2
    rcases k _ _ o with h | ⟨a, b, c, d, e, f⟩
    · rw [h]; simp [sz]
    · unfold Pt.cF; rw [if_neg a, if_neg b, if_neg c, if_neg d, if_neg e, if_neg f]; simp [sz]
  by_cases h4 : q = 4
  · subst h4
    have ev : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    have k : ∀ x y z u : Fin 6, Even (legs I₄ ![x, y, z, u]) →
      s2 x y * s2 x z * s2 x u * (s2 y z * s2 y u) * s2 z u = 0 ∨
      (2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) + 2 ^ (u : ℕ) ≠ 15 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) + 2 ^ (u : ℕ) ≠ 27 ∧
      2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) + 2 ^ (u : ℕ) ≠ 43 ∧ 2 ^ (x : ℕ) + 2 ^ (y : ℕ) + 2 ^ (z : ℕ) + 2 ^ (u : ℕ) ≠ 46) := by
      decide +kernel
    have o : Even (legs I₄ v) := by
      rw [Int.odd_iff] at h; rw [Nat.even_iff]; push_cast at hq h; omega
    rw [ev] at o ⊢
    show frm p.cG 4 ![v 0, v 1, v 2, v 3] = 0
    rw [frm_four]; unfold e4
    rcases k _ _ _ _ o with h | ⟨a, b, c, d⟩
    · rw [h]; simp [sz]
    · unfold Pt.cG; rw [if_neg a, if_neg b, if_neg c, if_neg d]; simp [sz]
  rw [F_zero p h2 h4]; rfl

end QGdSTo
#print axioms QGdSTo.ric_eq
#print axioms QGdSTo.projF
