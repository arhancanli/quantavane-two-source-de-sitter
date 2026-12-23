import QGdSToEin
import QGdSToNewton

/-! # Theorem 1 (a): a de Sitter solution whose only sources are O4-planes along `e₄` and D6-branes along `e₁ e₂ e₃` -/

namespace QGdSTo
open Finset QGdS QGdSEx
set_option maxHeartbeats 1000000

/-- The equations have an exact real solution, with a positive charge of the O4-planes and a negative charge of the
D6-branes. -/
theorem exists_point : ∃ p : Pt, p.Eqs ∧ 0 < p.t₄ ∧ p.t₆ < 0 := by
  obtain ⟨y, hb, h⟩ := exists_raw
  have b3 : y 3 < 0 := by
    have := (abs_le.1 (hb 3)).2
    rw [show ((eqX 3 : ℤ) : ℝ) = ((-68494 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have b4 : y 4 < 0 := by
    have := (abs_le.1 (hb 4)).2
    rw [show ((eqX 4 : ℤ) : ℝ) = ((-7574 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have b11 : y 11 < 0 := by
    have := (abs_le.1 (hb 11)).2
    rw [show ((eqX 11 : ℤ) : ℝ) = ((-42171 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have b13 : y 13 < 0 := by
    have := (abs_le.1 (hb 13)).2
    rw [show ((eqX 13 : ℤ) : ℝ) = ((-6475 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have e0 : 400000000 + (y 0 * y 19 + y 1 * y 18 - y 2 * y 16 + y 3 * y 11 + y 4 * y 13 - y 5 * y 15 + y 6 * y 13 - y 7 * y 12 + y 8 * y 10 + y 10 ^ 2 + y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 + y 14 ^ 2 + y 15 ^ 2 + y 16 ^ 2 + y 17 ^ 2 + y 18 ^ 2 + y 19 ^ 2) = 0 := by
    have := h 0
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e1 : -y 0 * y 19 - y 1 * y 18 + y 2 * y 16 - 3 * y 3 * y 11 - 3 * y 4 * y 13 + 2 * y 5 ^ 2 + y 5 * y 15 + 2 * y 6 ^ 2 - y 6 * y 13 + 2 * y 7 ^ 2 + y 7 * y 12 + 2 * y 8 ^ 2 - y 8 * y 10 + 2 * y 9 ^ 2 - 3 * y 10 ^ 2 - 3 * y 11 ^ 2 - 3 * y 12 ^ 2 - 3 * y 13 ^ 2 - 3 * y 14 ^ 2 - 3 * y 15 ^ 2 - y 16 ^ 2 - y 17 ^ 2 - y 18 ^ 2 - y 19 ^ 2 = 0 := by
    have := h 1
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e2 : -2 * y 0 ^ 2 - y 0 * y 19 - y 1 * y 18 + y 2 * y 16 + 2 * y 3 ^ 2 + y 3 * y 11 + y 4 * y 13 - 2 * y 5 ^ 2 + y 5 * y 15 - 2 * y 6 ^ 2 - y 6 * y 13 - 2 * y 7 ^ 2 + y 7 * y 12 - y 8 * y 10 - y 10 ^ 2 - y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 + y 14 ^ 2 + y 15 ^ 2 - y 16 ^ 2 - y 17 ^ 2 - y 18 ^ 2 + y 19 ^ 2 = 0 := by
    have := h 2
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e3 : y 3 * y 4 - y 7 * y 8 - y 10 * y 12 - y 11 * y 13 = 0 := by
    have := h 3
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e4 : -y 0 * y 1 - y 10 * y 14 - y 11 * y 15 + y 18 * y 19 = 0 := by
    have := h 4
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e5 : y 0 * y 2 - y 5 * y 9 + y 16 * y 19 = 0 := by
    have := h 5
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e6 : -y 0 * y 19 - y 1 * y 18 + y 2 * y 16 + y 3 * y 11 + 2 * y 4 ^ 2 + y 4 * y 13 - 2 * y 5 ^ 2 + y 5 * y 15 - y 6 * y 13 + y 7 * y 12 - 2 * y 8 ^ 2 - y 8 * y 10 - 2 * y 9 ^ 2 + y 10 ^ 2 + y 11 ^ 2 - y 12 ^ 2 - y 13 ^ 2 + y 14 ^ 2 + y 15 ^ 2 - y 16 ^ 2 - y 17 ^ 2 - y 18 ^ 2 - y 19 ^ 2 = 0 := by
    have := h 6
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e7 : -y 5 * y 6 - y 12 * y 14 - y 13 * y 15 = 0 := by
    have := h 7
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e8 : -y 0 * y 19 - 2 * y 1 ^ 2 - y 1 * y 18 + y 2 * y 16 + y 3 * y 11 + y 4 * y 13 + y 5 * y 15 - 2 * y 6 ^ 2 - y 6 * y 13 - 2 * y 7 ^ 2 + y 7 * y 12 - 2 * y 8 ^ 2 - y 8 * y 10 + y 10 ^ 2 + y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 - y 14 ^ 2 - y 15 ^ 2 - y 16 ^ 2 + y 17 ^ 2 + y 18 ^ 2 - y 19 ^ 2 = 0 := by
    have := h 8
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e9 : -y 8 * y 9 + y 16 * y 17 = 0 := by
    have := h 9
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e10 : y 1 * y 2 + y 16 * y 18 = 0 := by
    have := h 10
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e11 : 2 * y 0 ^ 2 + y 0 * y 19 + 2 * y 1 ^ 2 + y 1 * y 18 + 2 * y 2 ^ 2 - y 2 * y 16 - 2 * y 3 ^ 2 - y 3 * y 11 - 2 * y 4 ^ 2 - y 4 * y 13 - y 5 * y 15 + y 6 * y 13 - y 7 * y 12 + y 8 * y 10 + y 10 ^ 2 + y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 + y 14 ^ 2 + y 15 ^ 2 - y 16 ^ 2 - y 17 ^ 2 - y 18 ^ 2 - y 19 ^ 2 = 0 := by
    have := h 11
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e12 : -2 * y 0 ^ 2 - 4 * y 0 * y 3 - y 0 * y 19 - 2 * y 1 ^ 2 - y 1 * y 18 - 2 * y 2 ^ 2 + y 2 * y 16 - 2 * y 3 ^ 2 - y 3 * y 11 - 2 * y 4 ^ 2 - y 4 * y 13 - 2 * y 5 ^ 2 + y 5 * y 15 - 2 * y 6 ^ 2 - y 6 * y 13 + y 7 * y 12 - y 8 * y 10 - 2 * y 9 ^ 2 - y 10 ^ 2 + y 11 ^ 2 - y 12 ^ 2 + y 13 ^ 2 - y 14 ^ 2 + y 15 ^ 2 + y 16 ^ 2 - y 17 ^ 2 + y 18 ^ 2 + y 19 ^ 2 = 0 := by
    have := h 12
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e13 : -y 6 * y 7 - y 10 * y 11 - y 12 * y 13 - y 14 * y 15 - y 17 * y 18 = 0 := by
    have := h 13
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e14 : -y 0 * y 19 - y 1 * y 18 - 2 * y 2 ^ 2 + y 2 * y 16 - y 3 * y 11 - y 4 * y 13 + y 5 * y 15 - y 6 * y 13 - 2 * y 7 ^ 2 + y 7 * y 12 - 2 * y 8 ^ 2 - y 8 * y 10 - 2 * y 9 ^ 2 + y 10 ^ 2 - y 11 ^ 2 + y 12 ^ 2 - y 13 ^ 2 + y 14 ^ 2 - y 15 ^ 2 + y 16 ^ 2 + y 17 ^ 2 - y 18 ^ 2 - y 19 ^ 2 = 0 := by
    have := h 14
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e15 : -y 3 * y 7 - y 4 * y 8 = 0 := by
    have := h 15
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e16 : y 1 * y 6 - y 12 * y 17 - y 13 * y 18 = 0 := by
    have := h 16
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e17 : -y 0 * y 5 + y 2 * y 9 + y 10 * y 17 + y 11 * y 18 - y 15 * y 19 = 0 := by
    have := h 17
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e18 : -y 0 * y 6 + y 13 * y 19 = 0 := by
    have := h 18
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  have e19 : -y 0 * y 10 - y 1 * y 14 + y 5 * y 17 + y 8 * y 19 = 0 := by
    have := h 19
    simp only [qf, eqL, eqc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at this
    push_cast at this; linear_combination this
  clear h hb
  refine ⟨⟨y 0 / 10000, y 1 / 10000, y 2 / 10000, y 3 / 10000, y 4 / 10000, y 5 / 10000, y 6 / 10000, y 7 / 10000, y 8 / 10000, y 9 / 10000, y 10 / 10000, y 11 / 10000, y 12 / 10000, y 13 / 10000, y 14 / 10000, y 15 / 10000, y 16 / 10000, y 17 / 10000, y 18 / 10000, y 19 / 10000,
    (-y 0 * y 19 - y 1 * y 18 + y 2 * y 16 + y 5 * y 15 - y 6 * y 13 + y 7 * y 12 - y 8 * y 10) / 10000 ^ 2, (-y 3 * y 11 - y 4 * y 13) / 10000 ^ 2⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · linear_combination (1 / 10000 ^ 2) * e0
  · linear_combination (1 / 10000 ^ 2) * e1
  · linear_combination (1 / 10000 ^ 2) * e2
  · linear_combination (1 / 10000 ^ 2) * e3
  · linear_combination (1 / 10000 ^ 2) * e4
  · linear_combination (1 / 10000 ^ 2) * e5
  · linear_combination (1 / 10000 ^ 2) * e6
  · linear_combination (1 / 10000 ^ 2) * e7
  · linear_combination (1 / 10000 ^ 2) * e8
  · linear_combination (1 / 10000 ^ 2) * e9
  · linear_combination (1 / 10000 ^ 2) * e10
  · linear_combination (1 / 10000 ^ 2) * e11
  · linear_combination (1 / 10000 ^ 2) * e12
  · linear_combination (1 / 10000 ^ 2) * e13
  · linear_combination (1 / 10000 ^ 2) * e14
  · linear_combination (-1 / 10000 ^ 2) * e15
  · ring
  · ring
  · linear_combination (1 / 10000 ^ 2) * e16
  · linear_combination (1 / 10000 ^ 2) * e17
  · linear_combination (1 / 10000 ^ 2) * e18
  · linear_combination (1 / 10000 ^ 2) * e19
  · show 0 < (-y 0 * y 19 - y 1 * y 18 + y 2 * y 16 + y 5 * y 15 - y 6 * y 13 + y 7 * y 12 - y 8 * y 10) / 10000 ^ 2
    refine div_pos ?_ (by norm_num)
    linarith [mul_pos_of_neg_of_neg b3 b11, mul_pos_of_neg_of_neg b4 b13, e0, sq_nonneg (y 10), sq_nonneg (y 11), sq_nonneg (y 12), sq_nonneg (y 13), sq_nonneg (y 14), sq_nonneg (y 15), sq_nonneg (y 16), sq_nonneg (y 17), sq_nonneg (y 18), sq_nonneg (y 19)]
  · show (-y 3 * y 11 - y 4 * y 13) / 10000 ^ 2 < 0
    refine div_neg_of_neg_of_pos ?_ (by norm_num)
    linarith [mul_pos_of_neg_of_neg b3 b11, mul_pos_of_neg_of_neg b4 b13]

/-- **Theorem 1 (a), equations.** In four dimensions (`6 = 10 - d`) the equations of type IIA supergravity with constant
dilaton, constant fluxes on a unimodular Lie algebra and smeared sources have a de Sitter solution, `Λ = 1`, whose only
sources are one set of O4-planes along `e₄` (positive charge) and one set of D6-branes along `e₁ e₂ e₃` (negative
charge). Only the projection of the O4-planes is imposed. -/
theorem exists_deSitter_O4_D6 : ∃ D : Config 6, D.IsSolution ∧ D.Λ = 1 ∧ 0 < D.t {3} ∧ D.t {0, 1, 2} < 0 ∧
    (∀ I, I ≠ {3} → I ≠ {0, 1, 2} → D.t I = 0) ∧ (∀ I, D.O I ↔ I = {3}) := by
  obtain ⟨p, h, h4, h6⟩ := exists_point
  refine ⟨p.cfg, isSolution p h h6.le, rfl, ?_, ?_, ?_, fun I => Iff.rfl⟩
  · show 0 < (if (I₄ : Finset (Fin 6)) = I₄ then p.t₄ else 0) + (if (I₄ : Finset (Fin 6)) = I₆ then p.t₆ else 0)
    rw [if_pos rfl, if_neg (by decide)]; linarith
  · show (if (I₆ : Finset (Fin 6)) = I₄ then p.t₄ else 0) + (if (I₆ : Finset (Fin 6)) = I₆ then p.t₆ else 0) < 0
    rw [if_neg (by decide), if_pos rfl]; linarith
  · intro I h1 h2
    show (if I = I₄ then p.t₄ else 0) + (if I = I₆ then p.t₆ else 0) = 0
    rw [if_neg h1, if_neg h2]; ring

end QGdSTo
#print axioms QGdSTo.exists_point
#print axioms QGdSTo.exists_deSitter_O4_D6
