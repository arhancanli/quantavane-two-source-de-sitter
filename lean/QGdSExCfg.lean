import QGdSExForm

/-! # The configuration with O5-planes along `e₁ e₂` and O7-planes along `e₂ e₄ e₅ e₆`

Indices are shifted by one: the paper's `e₁, …, e₆` are `0, …, 5`. The Lie algebra is a sum of two three-dimensional
ideals: `[e₁,e₄] = P e₃`, `[e₄,e₃] = R e₁`, `[e₃,e₁] = Q e₄`; `[e₅,e₆] = b e₂`, `[e₂,e₅] = k e₆`, `[e₆,e₂] = k e₅`.
`H = h₁ e¹²⁴ + h₂ e³⁵⁶`, `F₁ = φ e⁴`, `F₃ = a e¹⁵⁶ + c e²³⁴`. This file: Lie algebra, Ricci tensor, projections. -/

namespace QGdSEx
open Finset QGdS QGdS.Torus

/-- The twelve real parameters. -/
structure Pt where
  (P Q R b k φ h₁ h₂ a c t₅ t₇ : ℝ)

/-- The twelve equations of the paper (table in the section "The solution with O5- and O7-planes"), `Λ = 1`. -/
structure Pt.Eqs (p : Pt) : Prop where
  lam : 4 = p.t₅ + p.t₇ - p.φ ^ 2 - p.a ^ 2 - p.c ^ 2
  dil : 4 * p.φ ^ 2 + 2 * (p.a ^ 2 + p.c ^ 2) = 2 * p.t₅ + 4 * p.t₇ + 2 * (p.h₁ ^ 2 + p.h₂ ^ 2)
  dH : p.b * p.h₁ = p.P * p.h₂
  f3 : p.b * p.a = -p.R * p.c
  heq : p.φ * p.c = p.b * p.h₂ + p.P * p.h₁
  bi1 : p.t₇ = p.φ * p.Q
  bi3 : p.t₅ = p.a * p.R - p.b * p.c - p.h₂ * p.φ
  e1 : 1 / 2 * (p.R ^ 2 - (p.P - p.Q) ^ 2) = 1 / 2 * (p.h₁ ^ 2 + p.a ^ 2 + p.t₅)
    - 1 / 4 * (p.t₅ + p.t₇ + p.φ ^ 2 + p.a ^ 2 + p.c ^ 2)
  e2 : 1 / 2 * p.b ^ 2 = 1 / 2 * (p.h₁ ^ 2 + p.c ^ 2 + p.t₅ + p.t₇)
    - 1 / 4 * (p.t₅ + p.t₇ + p.φ ^ 2 + p.a ^ 2 + p.c ^ 2)
  e3 : 1 / 2 * (p.P ^ 2 - (p.Q - p.R) ^ 2) = 1 / 2 * (p.h₂ ^ 2 + p.c ^ 2)
    - 1 / 4 * (p.t₅ + p.t₇ + p.φ ^ 2 + p.a ^ 2 + p.c ^ 2)
  e4 : 1 / 2 * (p.Q ^ 2 - (p.P - p.R) ^ 2) = 1 / 2 * (p.h₁ ^ 2 + p.φ ^ 2 + p.c ^ 2 + p.t₇)
    - 1 / 4 * (p.t₅ + p.t₇ + p.φ ^ 2 + p.a ^ 2 + p.c ^ 2)
  e5 : p.b * p.k - 1 / 2 * p.b ^ 2 = 1 / 2 * (p.h₂ ^ 2 + p.a ^ 2 + p.t₇)
    - 1 / 4 * (p.t₅ + p.t₇ + p.φ ^ 2 + p.a ^ 2 + p.c ^ 2)

/-- `[e_x, e_y]` is a multiple of `e_z` with `z = br x y` … -/
def br : Fin 6 → Fin 6 → Fin 6 := ![![0, 0, 3, 2, 0, 0], ![0, 0, 0, 0, 5, 4], ![3, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0], ![0, 5, 0, 0, 0, 1], ![0, 4, 0, 0, 1, 0]]
/-- … with the coefficient `co x y`. -/
noncomputable def Pt.co (p : Pt) : Fin 6 → Fin 6 → ℝ := ![![0, 0, -p.Q, p.P, 0, 0], ![0, 0, 0, 0, p.k, -p.k],
  ![p.Q, 0, 0, -p.R, 0, 0], ![-p.P, 0, p.R, 0, 0, 0], ![0, -p.k, 0, 0, 0, p.b], ![0, p.k, 0, 0, -p.b, 0]]
/-- signs of `co` -/
def cs : Fin 6 → Fin 6 → ℤ := ![![0, 0, -1, 1, 0, 0], ![0, 0, 0, 0, 1, -1],
  ![1, 0, 0, -1, 0, 0], ![-1, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 1, 0, 0, -1, 0]]

/-- structure constants, `[e_x, e_y] = ∑ f z x y e_z` -/
noncomputable def Pt.f (p : Pt) (z x y : Fin 6) : ℝ := if z = br x y then p.co x y else 0

variable (p : Pt)

theorem co_zero {x y : Fin 6} (h : cs x y = 0) : p.co x y = 0 := by
  revert h
  fin_cases x <;> fin_cases y <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))

theorem co_anti (x y : Fin 6) : p.co y x = -p.co x y := by
  fin_cases x <;> fin_cases y <;> first
    | exact neg_zero.symm
    | rfl
    | exact (neg_neg _).symm

theorem co_self (x : Fin 6) : p.co x x = 0 := by linarith [co_anti p x x]

theorem br_symm : ∀ x y, br y x = br x y := by decide

theorem sumf (x y : Fin 6) (g : Fin 6 → ℝ) : ∑ z, p.f z x y * g z = p.co x y * g (br x y) := by
  simp only [Pt.f, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

theorem f_anti (x y z : Fin 6) : p.f x y z = -p.f x z y := by
  unfold Pt.f; rw [br_symm z y, co_anti p z y]; split_ifs <;> simp

theorem jac0 : ∀ x y z : Fin 6, x ≠ y → y ≠ z → z ≠ x → cs x y = 0 ∨ cs (br x y) z = 0 := by decide +kernel

theorem f_jac (e x y z : Fin 6) :
    ∑ u, (p.f u x y * p.f e u z + p.f u y z * p.f e u x + p.f u z x * p.f e u y) = 0 := by
  simp only [sum_add_distrib]
  rw [sumf p x y (fun u => p.f e u z), sumf p y z (fun u => p.f e u x), sumf p z x (fun u => p.f e u y)]
  by_cases h1 : x = y
  · subst h1; rw [co_self, co_anti p x z, br_symm x z]; ring
  by_cases h2 : y = z
  · subst h2; rw [co_self, co_anti p x y, br_symm x y]; ring
  by_cases h3 : z = x
  · subst h3; rw [co_self, co_anti p z y, br_symm z y]; ring
  have k : ∀ x y z : Fin 6, x ≠ y → y ≠ z → z ≠ x → p.co x y * p.f e (br x y) z = 0 := by
    intro x y z a1 a2 a3
    rcases jac0 x y z a1 a2 a3 with h | h
    · rw [co_zero p h, zero_mul]
    · unfold Pt.f; rw [co_zero p h]; simp
  rw [k x y z h1 h2 h3, k y z x h2 h3 h1, k z x y h3 h1 h2]; ring

theorem unim0 : ∀ x y : Fin 6, x = br x y → cs x y = 0 := by decide

theorem f_unim (y : Fin 6) : ∑ x, p.f x x y = 0 := by
  refine sum_eq_zero fun x _ => ?_
  unfold Pt.f
  split_ifs with h
  · exact co_zero p (unim0 x y h)
  · rfl

/-! The Ricci tensor. -/

/-- the diagonal of the Ricci tensor -/
noncomputable def Pt.rd : Fin 6 → ℝ := ![1 / 2 * (p.R ^ 2 - (p.P - p.Q) ^ 2), 1 / 2 * p.b ^ 2,
  1 / 2 * (p.P ^ 2 - (p.Q - p.R) ^ 2), 1 / 2 * (p.Q ^ 2 - (p.P - p.R) ^ 2),
  p.b * p.k - 1 / 2 * p.b ^ 2, p.b * p.k - 1 / 2 * p.b ^ 2]

theorem ric_eq (x y : Fin 6) : ric p.f x y = -(1 / 2) * ∑ z, p.co x z * p.f z y (br x z)
    - 1 / 2 * ∑ z, p.co x z * p.f (br x z) y z + 1 / 4 * ∑ u, ∑ z, p.f x u z * p.f y u z := by
  have a1 : ∑ a, ∑ c, p.f a x c * p.f c y a = ∑ z, p.co x z * p.f z y (br x z) := by
    rw [sum_comm]; exact sum_congr rfl fun z _ => sumf p x z (fun a => p.f z y a)
  have a2 : ∑ a, ∑ c, p.f a x c * p.f a y c = ∑ z, p.co x z * p.f (br x z) y z := by
    rw [sum_comm]; exact sum_congr rfl fun z _ => sumf p x z (fun a => p.f a y z)
  unfold ric; rw [a1, a2]

theorem ric0 : ∀ x y z : Fin 6, x ≠ y → (cs x z = 0 ∨ (z ≠ br y (br x z) ∨ cs y (br x z) = 0)) ∧
    (cs x z = 0 ∨ (br x z ≠ br y z ∨ cs y z = 0)) := by decide +kernel

theorem ric_off {x y : Fin 6} (h : x ≠ y) : ric p.f x y = 0 := by
  have z1 : ∑ z, p.co x z * p.f z y (br x z) = 0 := sum_eq_zero fun z _ => by
    unfold Pt.f
    rcases (ric0 x y z h).1 with h | h | h
    · rw [co_zero p h, zero_mul]
    · rw [if_neg h, mul_zero]
    · rw [co_zero p h]; simp
  have z2 : ∑ z, p.co x z * p.f (br x z) y z = 0 := sum_eq_zero fun z _ => by
    unfold Pt.f
    rcases (ric0 x y z h).2 with h | h | h
    · rw [co_zero p h, zero_mul]
    · rw [if_neg h, mul_zero]
    · rw [co_zero p h]; simp
  have z3 : ∑ u, ∑ z, p.f x u z * p.f y u z = 0 := sum_eq_zero fun u _ => sum_eq_zero fun z _ => by
    unfold Pt.f
    by_cases h1 : x = br u z
    · rw [if_neg (show ¬ y = br u z from fun h2 => h (h1.trans h2.symm)), mul_zero]
    · rw [if_neg h1, zero_mul]
  rw [ric_eq, z1, z2, z3]; ring

theorem ric_diag (x : Fin 6) : ric p.f x x = p.rd x := by
  rw [ric_eq]
  simp only [Fin.sum_univ_six]
  fin_cases x <;> simp [Pt.f, br, Pt.co, Pt.rd] <;> ring

/-! The fluxes and the sources. -/

/-- O5-planes along `e₁ e₂` -/
abbrev I₅ : Finset (Fin 6) := {0, 1}
/-- O7-planes along `e₂ e₄ e₅ e₆` -/
abbrev I₇ : Finset (Fin 6) := {1, 3, 4, 5}
/-- complement of `{0, 1, 3}`: `perpVol S₁ = e¹²⁴` -/
abbrev S₁ : Finset (Fin 6) := {2, 4, 5}
/-- `perpVol S₂ = e³⁵⁶` -/
abbrev S₂ : Finset (Fin 6) := {0, 1, 3}
/-- `perpVol S₃ = e⁴` -/
abbrev S₃ : Finset (Fin 6) := {0, 1, 2, 4, 5}
/-- `perpVol S₄ = e¹⁵⁶` -/
abbrev S₄ : Finset (Fin 6) := {1, 2, 3}
/-- `perpVol S₅ = e²³⁴` -/
abbrev S₅ : Finset (Fin 6) := {0, 4, 5}

/-- The configuration of the paper, `Λ = 1`. -/
noncomputable def Pt.cfg : Config 6 where
  f := p.f
  H := fun v => p.h₁ * perpVol S₁ 3 v + p.h₂ * perpVol S₂ 3 v
  F := fun q v => p.φ * perpVol S₃ q v + (p.a * perpVol S₄ q v + p.c * perpVol S₅ q v)
  t := fun I => (if I = I₅ then p.t₅ else 0) + (if I = I₇ then p.t₇ else 0)
  ε := fun _ => 1
  O := fun I => I = I₅ ∨ I = I₇
  Λ := 1

theorem F_zero {q : ℕ} (h1 : q ≠ 1) (h3 : q ≠ 3) : p.cfg.F q = 0 := by
  funext v
  show p.φ * perpVol S₃ q v + (p.a * perpVol S₄ q v + p.c * perpVol S₅ q v) = 0
  have a3 : (S₃ᶜ).card = 1 := by decide
  have a4 : (S₄ᶜ).card = 3 := by decide
  have a5 : (S₅ᶜ).card = 3 := by decide
  rw [pv_deg (I := S₃) (by omega), pv_deg (I := S₄) (by omega), pv_deg (I := S₅) (by omega)]; simp

theorem F_one : p.cfg.F 1 = fun v => p.φ * perpVol S₃ 1 v := by
  funext v
  show p.φ * perpVol S₃ 1 v + (p.a * perpVol S₄ 1 v + p.c * perpVol S₅ 1 v) = _
  rw [pv_deg (I := S₄) (by decide), pv_deg (I := S₅) (by decide)]; simp

theorem F_three : p.cfg.F 3 = fun v => p.a * perpVol S₄ 3 v + p.c * perpVol S₅ 3 v := by
  funext v
  show p.φ * perpVol S₃ 3 v + (p.a * perpVol S₄ 3 v + p.c * perpVol S₅ 3 v) = _
  rw [pv_deg (I := S₃) (by decide)]; simp

theorem comb_alt {k : ℕ} {A B : Ten 6 k} (hA : Alt A) (hB : Alt B) (x y : ℝ) :
    Alt (fun v => x * A v + y * B v) := by
  intro v σ; show x * A _ + y * B _ = _ * (x * A v + y * B v); rw [hA, hB]; ring

theorem H_alt : Alt p.cfg.H := comb_alt (pv_alt _ _) (pv_alt _ _) _ _

theorem F_alt (q : ℕ) : Alt (p.cfg.F q) := by
  intro v σ
  show p.φ * perpVol S₃ q (v ∘ σ) + (p.a * perpVol S₄ q (v ∘ σ) + p.c * perpVol S₅ q (v ∘ σ))
    = sg σ * (p.φ * perpVol S₃ q v + (p.a * perpVol S₄ q v + p.c * perpVol S₅ q v))
  rw [pv_alt S₃ q, pv_alt S₄ q, pv_alt S₅ q]; ring

theorem sum_t (g : Finset (Fin 6) → ℝ) : ∑ I, p.cfg.t I * g I = p.t₅ * g I₅ + p.t₇ * g I₇ := by
  show ∑ I, ((if I = I₅ then p.t₅ else 0) + (if I = I₇ then p.t₇ else 0)) * g I = _
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem src_eq (k : ℕ) (v) : p.cfg.src k v = p.t₅ * perpVol I₅ k v + p.t₇ * perpVol I₇ k v := by
  rw [← sum_t p (fun I => perpVol I k v)]
  show ∑ I, (1 : ℝ) * p.cfg.t I * perpVol I k v = _
  simp only [one_mul]

/-! The O-plane projections. -/

theorem par0 : ∀ x y : Fin 6, (Odd (legs I₅ ![br x y, x, y]) → cs x y = 0) ∧
    (Odd (legs I₇ ![br x y, x, y]) → cs x y = 0) := by decide +kernel

theorem projf (I : Finset (Fin 6)) (hI : p.cfg.O I) (z x y : Fin 6) (h : Odd (legs I ![z, x, y])) :
    p.cfg.f z x y = 0 := by
  show (if z = br x y then p.co x y else 0) = 0
  split_ifs with e
  · subst e
    rcases hI with rfl | rfl
    · exact co_zero p ((par0 x y).1 h)
    · exact co_zero p ((par0 x y).2 h)
  · rfl

theorem projH (I : Finset (Fin 6)) (hI : p.cfg.O I) (v : Fin 3 → Fin 6) (h : Even (legs I v)) :
    p.cfg.H v = 0 := by
  have a1 : perpVol S₁ 3 v = 0 := by
    by_contra h0
    rw [(legs_of_pv h0).2] at h
    rcases hI with rfl | rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have a2 : perpVol S₂ 3 v = 0 := by
    by_contra h0
    rw [(legs_of_pv h0).2] at h
    rcases hI with rfl | rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  show p.h₁ * perpVol S₁ 3 v + p.h₂ * perpVol S₂ 3 v = 0
  rw [a1, a2]; ring

theorem par1 : ((I₅ᶜ).card = 4 ∧ (I₇ᶜ).card = 2) ∧ ((S₃ᶜ).card = 1 ∧ (S₃ᶜ ∩ I₅ᶜ).card = 1 ∧ (S₃ᶜ ∩ I₇ᶜ).card = 0) ∧
    ((S₄ᶜ).card = 3 ∧ (S₄ᶜ ∩ I₅ᶜ).card = 2 ∧ (S₄ᶜ ∩ I₇ᶜ).card = 1) ∧
    ((S₅ᶜ).card = 3 ∧ (S₅ᶜ ∩ I₅ᶜ).card = 2 ∧ (S₅ᶜ ∩ I₇ᶜ).card = 1) := by decide +kernel

theorem projF (I : Finset (Fin 6)) (hI : p.cfg.O I) (q : ℕ) (v : Fin q → Fin 6) (j : ℤ)
    (hq : (q : ℤ) = (Iᶜ).card - 1 - 2 * j) (h : Odd ((legs I v : ℤ) + (Iᶜ).card + j)) :
    p.cfg.F q v = 0 := by
  obtain ⟨⟨c5, c7⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩, ⟨g1, g2, g3⟩⟩ := par1
  have key : ∀ S : Finset (Fin 6), (S = S₃ ∨ S = S₄ ∨ S = S₅) → perpVol S q v = 0 := by
    intro S hS
    by_contra h0
    obtain ⟨u1, u2⟩ := legs_of_pv (I := I) h0
    rw [u2] at h
    rcases hI with rfl | rfl <;> rcases hS with rfl | rfl | rfl <;>
      simp only [c5, c7, d1, d2, d3, e1, e2, e3, g1, g2, g3] at u1 hq h <;> subst u1 <;>
      rw [Int.odd_iff] at h <;> push_cast at hq h <;> omega
  show p.φ * perpVol S₃ q v + (p.a * perpVol S₄ q v + p.c * perpVol S₅ q v) = 0
  rw [key S₃ (Or.inl rfl), key S₄ (Or.inr (Or.inl rfl)), key S₅ (Or.inr (Or.inr rfl))]; ring

/-! Components. -/

theorem H_at (x y z : Fin 6) : p.cfg.H ![x, y, z] = p.h₁ * perpVol S₁ 3 ![x, y, z] + p.h₂ * perpVol S₂ 3 ![x, y, z] := rfl

theorem v1 (x y z : Fin 6) : perpVol S₁ 3 ![x, y, z] = dl 0 x * dl 1 y * dl 3 z - dl 0 x * dl 1 z * dl 3 y
      - dl 0 y * dl 1 x * dl 3 z + dl 0 y * dl 1 z * dl 3 x + dl 0 z * dl 1 x * dl 3 y
      - dl 0 z * dl 1 y * dl 3 x := pv_three 0 1 3 (by decide) (by decide) (by decide) x y z
theorem v2 (x y z : Fin 6) : perpVol S₂ 3 ![x, y, z] = dl 2 x * dl 4 y * dl 5 z - dl 2 x * dl 4 z * dl 5 y
      - dl 2 y * dl 4 x * dl 5 z + dl 2 y * dl 4 z * dl 5 x + dl 2 z * dl 4 x * dl 5 y
      - dl 2 z * dl 4 y * dl 5 x := pv_three 2 4 5 (by decide) (by decide) (by decide) x y z
theorem v4 (x y z : Fin 6) : perpVol S₄ 3 ![x, y, z] = dl 0 x * dl 4 y * dl 5 z - dl 0 x * dl 4 z * dl 5 y
      - dl 0 y * dl 4 x * dl 5 z + dl 0 y * dl 4 z * dl 5 x + dl 0 z * dl 4 x * dl 5 y
      - dl 0 z * dl 4 y * dl 5 x := pv_three 0 4 5 (by decide) (by decide) (by decide) x y z
theorem v5 (x y z : Fin 6) : perpVol S₅ 3 ![x, y, z] = dl 1 x * dl 2 y * dl 3 z - dl 1 x * dl 2 z * dl 3 y
      - dl 1 y * dl 2 x * dl 3 z + dl 1 y * dl 2 z * dl 3 x + dl 1 z * dl 2 x * dl 3 y
      - dl 1 z * dl 2 y * dl 3 x := pv_three 1 2 3 (by decide) (by decide) (by decide) x y z
theorem v3 (x : Fin 6) : perpVol S₃ 1 ![x] = dl 3 x := pv_one 3 (by decide) (by decide) x
theorem v7 (x y : Fin 6) : perpVol I₇ 2 ![x, y] = dl 0 x * dl 2 y - dl 0 y * dl 2 x :=
  pv_two 0 2 (by decide) (by decide) (by decide) x y

theorem v55 : perpVol I₅ 4 ![2, 3, 4, 5] = 1 := by
  rw [← emb_eq (I := I₅) (k := 4) (by decide) ![2, 3, 4, 5] (by decide) (by decide), perpVol_self]

theorem v50 (x y z u : Fin 6) (h : x = 0 ∨ x = 1) : perpVol I₅ 4 ![x, y, z, u] = 0 := by
  refine pv_zero (i := 0) ?_
  show x ∈ I₅
  rcases h with rfl | rfl <;> decide

theorem d_two (B : Ten 6 2) (x y z : Fin 6) : dext p.f B ![x, y, z] = -(p.co x y * B ![br x y, z]
    + p.co y z * B ![br y z, x] + p.co z x * B ![br z x, y]) := by
  rw [dext_two (f_anti p)]
  simp only [sum_add_distrib]
  rw [sumf p x y (fun u => B ![u, z]), sumf p y z (fun u => B ![u, x]), sumf p z x (fun u => B ![u, y])]

theorem d_three {A : Ten 6 3} (hA : Alt A) (x y z u : Fin 6) : dext p.f A ![x, y, z, u]
    = -(p.co x y * A ![br x y, z, u] - p.co x z * A ![br x z, y, u] + p.co x u * A ![br x u, y, z]
      + p.co y z * A ![br y z, x, u] - p.co y u * A ![br y u, x, z] + p.co z u * A ![br z u, x, y]) := by
  rw [dext_three (f_anti p) hA]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sumf p x y (fun w => A ![w, z, u]), sumf p x z (fun w => A ![w, y, u]), sumf p x u (fun w => A ![w, y, z]),
    sumf p y z (fun w => A ![w, x, u]), sumf p y u (fun w => A ![w, x, z]), sumf p z u (fun w => A ![w, x, y])]

end QGdSEx
