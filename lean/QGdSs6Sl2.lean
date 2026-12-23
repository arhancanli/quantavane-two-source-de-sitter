import QGdSs6O6D6
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # The Lie algebra of the solution is `sl(2,ℝ) ⊕ sl(2,ℝ)`: an explicit frame of pairs of traceless `2 × 2` matrices

`X₁ = diag(1,-1)/2`, `X₂ = (0 1; 1 0)/2`, `X₀ = (0 -1; 1 0)/2`: `[X₀,X₁] = X₂`, `[X₀,X₂] = -X₁`, `[X₁,X₂] = -X₀`.
With `β = √(av)`, `w = √2`: `e₁ = β (X₁,X₁)`, `e₂ = β (X₂,X₂)`, `e₃ = -u (X₀,X₀)`, `e₄ = wβ (X₁,-X₁)`, `e₅ = wβ (X₂,-X₂)`,
`e₆ = wa (X₀,-X₀)`; `a = A/2`, `u = sA`, `v = sC`, `r = -1/2` (Section 3 of the paper). -/

namespace QGdSs6
open Finset QGdS QGdSTo QGdSTw
set_option maxHeartbeats 1000000

/-- `x₁ X₁ + x₂ X₂ + x₀ X₀` -/
noncomputable def sm (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0 / 2, (x 1 - x 2) / 2; (x 1 + x 2) / 2, -(x 0 / 2)]

theorem sm_trace (x) : (sm x).trace = 0 := by simp [sm, Matrix.trace, Fin.sum_univ_two]

theorem sm_comm (x z t : Fin 3 → ℝ) (h0 : x 1 * z 2 - x 2 * z 1 = t 0) (h1 : x 2 * z 0 - x 0 * z 2 = t 1)
    (h2 : x 1 * z 0 - x 0 * z 1 = t 2) : sm x * sm z - sm z * sm x = sm t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sm, Matrix.mul_apply, Fin.sum_univ_two, ← h0, ← h1, ← h2] <;> ring

theorem sm_sum (c : Fin 6 → ℝ) (φ : Fin 6 → Fin 3 → ℝ) : ∑ a, c a • sm (φ a) = sm (fun k => ∑ a, c a * φ a k) := by
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;> simp [sm, Fin.sum_univ_six] <;> ring

/-- coordinates of the frame in the first factor; the second factor has `-w` -/
def co6 (a u β w : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![β, 0, 0], ![0, β, 0], ![0, 0, -u], ![w * β, 0, 0], ![0, w * β, 0], ![0, 0, w * a]]

/-- the structure constants of `cS`, entry `f^a_(bc)` in row `b`, column `c` -/
def fT : Fin 6 → Fin 6 → Fin 6 → ℤ × ℕ := ![
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 3), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 3), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1)], ![(0, 0), (0, 0), (0, 0), (0, 0), (-2, 1), (0, 0)]],
  ![![(0, 0), (0, 0), (1, 3), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    ![(-1, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-2, 1)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (2, 1), (0, 0), (0, 0)]],
  ![![(0, 0), (1, 2), (0, 0), (0, 0), (0, 0), (0, 0)], ![(-1, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0)],
    ![(0, 0), (0, 0), (0, 0), (-2, 2), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (0, 0), (-1, 3), (0, 0), (0, 0), (0, 0)], ![(0, 0), (-1, 1), (0, 0), (0, 0), (0, 0), (0, 0)]],
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 1)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (0, 0), (0, 0), (-1, 3), (0, 0), (0, 0)], ![(0, 0), (0, 0), (1, 3), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (-1, 4), (0, 0)], ![(0, 0), (0, 0), (0, 0), (1, 4), (0, 0), (0, 0)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (-1, 4), (0, 0), (0, 0), (0, 0), (0, 0)],
    ![(1, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]]

theorem fT_eq : ∀ a b c, (cS.f a b c).1 = (fT a b c).1 ∧ ((fT a b c).1 ≠ 0 → (cS.f a b c).2 = (fT a b c).2) := by decide +kernel

theorem f_val (y : ℕ → ℝ) (a b c) : (cS.cfgA y).f a b c = ((fT a b c).1 : ℝ) * y (fT a b c).2 := by
  show ((cS.f a b c).1 : ℝ) * y (cS.f a b c).2 = _
  obtain ⟨h1, h2⟩ := fT_eq a b c
  by_cases h : (fT a b c).1 = 0
  · rw [h1, h]; simp
  · rw [h1, h2 h]

/-- The brackets in coordinates. -/
theorem co6_comm {y : ℕ → ℝ} {β w : ℝ} (hβ : β * β = y 1 * y 4) (hc : y 1 * y 4 = y 2 * y 3) (hw : w * w = 2) (b c : Fin 6) :
    sm (co6 (y 1) (y 3) β w b) * sm (co6 (y 1) (y 3) β w c) - sm (co6 (y 1) (y 3) β w c) * sm (co6 (y 1) (y 3) β w b)
      = ∑ a, (cS.cfgA y).f a b c • sm (co6 (y 1) (y 3) β w a) := by
  rw [sm_sum]
  simp only [f_val]
  apply sm_comm
  all_goals
    fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_six, fT, co6] <;> first | done | ring1 | grind

/-- The six pairs are linearly independent. -/
theorem co6_indep {a u β w : ℝ} (ha : 0 < a) (hu : 0 < u) (hβ : 0 < β) (hw : 0 < w) :
    LinearIndependent ℝ (fun i => (sm (co6 a u β w i), sm (co6 a u β (-w) i))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e1 : ∑ i, g i • sm (co6 a u β w i) = 0 := by
    have := congrArg Prod.fst hg; rw [Prod.fst_sum] at this; exact this
  have e2 : ∑ i, g i • sm (co6 a u β (-w) i) = 0 := by
    have := congrArg Prod.snd hg; rw [Prod.snd_sum] at this; exact this
  rw [sm_sum] at e1 e2
  have p1 := congrFun (congrFun e1 0) 0; have p2 := congrFun (congrFun e1 0) 1; have p3 := congrFun (congrFun e1 1) 0
  have q1 := congrFun (congrFun e2 0) 0; have q2 := congrFun (congrFun e2 0) 1; have q3 := congrFun (congrFun e2 1) 0
  simp [sm, co6, Fin.sum_univ_six] at p1 p2 p3 q1 q2 q3
  have hwβ : w * β ≠ 0 := (mul_pos hw hβ).ne'
  have hwa : w * a ≠ 0 := (mul_pos hw ha).ne'
  have g0 : g 0 = 0 := (mul_eq_zero.1 (by linarith : g 0 * β = 0)).resolve_right hβ.ne'
  have g1 : g 1 = 0 := (mul_eq_zero.1 (by linarith : g 1 * β = 0)).resolve_right hβ.ne'
  have g2 : g 2 = 0 := (mul_eq_zero.1 (by linarith : g 2 * u = 0)).resolve_right hu.ne'
  have g3 : g 3 = 0 := (mul_eq_zero.1 (by linarith : g 3 * (w * β) = 0)).resolve_right hwβ
  have g4 : g 4 = 0 := (mul_eq_zero.1 (by linarith : g 4 * (w * β) = 0)).resolve_right hwβ
  have g5 : g 5 = 0 := (mul_eq_zero.1 (by linarith : g 5 * (w * a) = 0)).resolve_right hwa
  intro i; fin_cases i <;> assumption

/-- **The solution on `sl(2,ℝ) ⊕ sl(2,ℝ)`.** The solution of `exists_deSitter_O6_D6` can be chosen such that its structure constants are
those of six linearly independent pairs `(P a, Q a)` of real traceless `2 × 2` matrices, with the commutator in each factor. -/
theorem exists_deSitter_O6_D6_sl2 : ∃ (D : Config 6) (P Q : Fin 6 → Matrix (Fin 2) (Fin 2) ℝ),
    (D.IsSolution ∧ D.Λ = 1 ∧ 0 < D.t {0, 1, 2} ∧ D.t {2, 3, 4} < 0 ∧
      (∀ I, I ≠ {0, 1, 2} → I ≠ {2, 3, 4} → D.t I = 0) ∧ (∀ I, D.O I ↔ I = {0, 1, 2})) ∧
    (∀ a, (P a).trace = 0 ∧ (Q a).trace = 0) ∧ LinearIndependent ℝ (fun a => (P a, Q a)) ∧
    (∀ b c, P b * P c - P c * P b = ∑ a, D.f a b c • P a) ∧ (∀ b c, Q b * Q c - Q c * Q b = ∑ a, D.f a b c • Q a) := by
  obtain ⟨y, y1, y3, y4, l, h⟩ := exists_point
  have hb : Real.sqrt (y 1 * y 4) * Real.sqrt (y 1 * y 4) = y 1 * y 4 := Real.mul_self_sqrt (mul_pos y1 y4).le
  have hw : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hw' : -Real.sqrt 2 * -Real.sqrt 2 = 2 := by rw [neg_mul_neg, hw]
  exact ⟨cS.cfgA y, fun a => sm (co6 (y 1) (y 3) (Real.sqrt (y 1 * y 4)) (Real.sqrt 2) a),
    fun a => sm (co6 (y 1) (y 3) (Real.sqrt (y 1 * y 4)) (-Real.sqrt 2) a), h, fun a => ⟨sm_trace _, sm_trace _⟩,
    co6_indep y1 y3 (Real.sqrt_pos.2 (mul_pos y1 y4)) (Real.sqrt_pos.2 (by norm_num)),
    fun b c => co6_comm hb l hw b c, fun b c => co6_comm hb l hw' b c⟩

end QGdSs6
#print axioms QGdSs6.exists_deSitter_O6_D6_sl2
