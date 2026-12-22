import QGdSExSol
import QGdSExNewton

/-! # Theorem 1: a de Sitter solution with exactly two source sets, O5 along `12` and O7 along `2456` -/

namespace QGdSEx
open Finset QGdS

/-- The twelve equations of the paper have an exact real solution within `10⁻³` of the printed numbers
(`P, Q, R, b, φ, h₁, h₂, a, c`), and both charges are positive there. -/
theorem exists_point : ∃ p : Pt, p.Eqs ∧ 0 < p.t₅ ∧ 0 < p.t₇ ∧
    (|p.P - (-154621 / 100000)| ≤ 1 / 1000 ∧ |p.Q - (128730 / 100000)| ≤ 1 / 1000 ∧
      |p.R - (-450296 / 100000)| ≤ 1 / 1000 ∧ |p.b - (-424055 / 100000)| ≤ 1 / 1000 ∧
      |p.φ - (578283 / 100000)| ≤ 1 / 1000 ∧ |p.h₁ - (-160665 / 100000)| ≤ 1 / 1000 ∧
      |p.h₂ - (-440631 / 100000)| ≤ 1 / 1000 ∧ |p.a - (-388726 / 100000)| ≤ 1 / 1000 ∧
      |p.c - (366073 / 100000)| ≤ 1 / 1000) := by
  obtain ⟨P, Q, R, b, φ, h₁, h₂, a, c, hb, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := exists_nine
  have hb' := hb
  obtain ⟨-, b1, b2, b3, b4, -, b6, b7, b8⟩ := hb'
  rw [abs_le] at b1 b2 b3 b4 b6 b7 b8
  have p1 : 0 < Q := by linarith [b1.1]
  have p2 : R < 0 := by linarith [b2.2]
  have p3 : b < 0 := by linarith [b3.2]
  have p4 : 0 < φ := by linarith [b4.1]
  have p6 : h₂ < 0 := by linarith [b6.2]
  have p7 : a < 0 := by linarith [b7.2]
  have p8 : 0 < c := by linarith [b8.1]
  have k0 : b * ((b ^ 2 + h₂ ^ 2 + φ * Q - 2 - φ ^ 2 - c ^ 2) / (2 * b))
      = (b ^ 2 + h₂ ^ 2 + φ * Q - 2 - φ ^ 2 - c ^ 2) / 2 := by
    rw [← mul_div_assoc, mul_comm 2 b, mul_div_mul_left _ _ p3.ne]
  refine ⟨⟨P, Q, R, b, (b ^ 2 + h₂ ^ 2 + φ * Q - 2 - φ ^ 2 - c ^ 2) / (2 * b), φ, h₁, h₂, a, c,
    a * R - b * c - h₂ * φ, φ * Q⟩, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, mul_pos p4 p1, hb⟩
  · show 4 = a * R - b * c - h₂ * φ + φ * Q - φ ^ 2 - a ^ 2 - c ^ 2
    linarith
  · show 4 * φ ^ 2 + 2 * (a ^ 2 + c ^ 2) = 2 * (a * R - b * c - h₂ * φ) + 4 * (φ * Q) + 2 * (h₁ ^ 2 + h₂ ^ 2)
    linarith
  · show b * h₁ = P * h₂
    linarith
  · show b * a = -R * c
    linarith
  · show φ * c = b * h₂ + P * h₁
    linarith
  · show 1 / 2 * (R ^ 2 - (P - Q) ^ 2) = 1 / 2 * (h₁ ^ 2 + a ^ 2 + (a * R - b * c - h₂ * φ))
      - 1 / 4 * (a * R - b * c - h₂ * φ + φ * Q + φ ^ 2 + a ^ 2 + c ^ 2)
    linear_combination (1 / 2) * e5 + (1 / 4) * e0
  · show 1 / 2 * b ^ 2 = 1 / 2 * (h₁ ^ 2 + c ^ 2 + (a * R - b * c - h₂ * φ) + φ * Q)
      - 1 / 4 * (a * R - b * c - h₂ * φ + φ * Q + φ ^ 2 + a ^ 2 + c ^ 2)
    linear_combination (1 / 2) * e6 - (1 / 4) * e0
  · show 1 / 2 * (P ^ 2 - (Q - R) ^ 2) = 1 / 2 * (h₂ ^ 2 + c ^ 2)
      - 1 / 4 * (a * R - b * c - h₂ * φ + φ * Q + φ ^ 2 + a ^ 2 + c ^ 2)
    linear_combination (1 / 2) * e7 + (1 / 4) * e0
  · show 1 / 2 * (Q ^ 2 - (P - R) ^ 2) = 1 / 2 * (h₁ ^ 2 + φ ^ 2 + c ^ 2 + φ * Q)
      - 1 / 4 * (a * R - b * c - h₂ * φ + φ * Q + φ ^ 2 + a ^ 2 + c ^ 2)
    linear_combination (1 / 2) * e8 + (1 / 4) * e0
  · show b * ((b ^ 2 + h₂ ^ 2 + φ * Q - 2 - φ ^ 2 - c ^ 2) / (2 * b)) - 1 / 2 * b ^ 2
      = 1 / 2 * (h₂ ^ 2 + a ^ 2 + φ * Q) - 1 / 4 * (a * R - b * c - h₂ * φ + φ * Q + φ ^ 2 + a ^ 2 + c ^ 2)
    rw [k0]; linear_combination (1 / 4) * e0
  · show 0 < a * R - b * c - h₂ * φ
    nlinarith [mul_pos_of_neg_of_neg p7 p2, mul_neg_of_neg_of_pos p3 p8, mul_neg_of_neg_of_pos p6 p4]

/-- **Theorem 1.** In four dimensions (`6 = 10 - d`) the equations of type IIB supergravity with constant dilaton,
constant fluxes on a unimodular Lie algebra and smeared sources have a de Sitter solution, `Λ = 1`, whose sources are
exactly two sets: O5-planes along `e₁ e₂` and O7-planes along `e₂ e₄ e₅ e₆`, both with positive charge. -/
theorem exists_deSitter_O5_O7 : ∃ D : Config 6, D.IsSolution ∧ D.Λ = 1 ∧
    0 < D.t {0, 1} ∧ 0 < D.t {1, 3, 4, 5} ∧ (∀ I, I ≠ {0, 1} → I ≠ {1, 3, 4, 5} → D.t I = 0) ∧
    (∀ I, D.O I ↔ I = {0, 1} ∨ I = {1, 3, 4, 5}) := by
  obtain ⟨p, h, h5, h7, -⟩ := exists_point
  refine ⟨p.cfg, isSolution p h, rfl, ?_, ?_, ?_, fun I => Iff.rfl⟩
  · show 0 < (if (I₅ : Finset (Fin 6)) = I₅ then p.t₅ else 0) + (if (I₅ : Finset (Fin 6)) = I₇ then p.t₇ else 0)
    rw [if_pos rfl, if_neg (by decide)]; linarith
  · show 0 < (if (I₇ : Finset (Fin 6)) = I₅ then p.t₅ else 0) + (if (I₇ : Finset (Fin 6)) = I₇ then p.t₇ else 0)
    rw [if_pos rfl, if_neg (by decide)]; linarith
  · intro I h1 h2
    show (if I = I₅ then p.t₅ else 0) + (if I = I₇ then p.t₇ else 0) = 0
    rw [if_neg h1, if_neg h2]; ring

/-- The definitions used by the no-go theorems are satisfiable with `Λ > 0` and exactly two source sets. -/
theorem exists_deSitter_two_sets : ∃ D : Config 6, D.IsSolution ∧ 0 < D.Λ ∧ ∃ I J, I ≠ J ∧ 0 < D.t I ∧ 0 < D.t J ∧
    ∀ K, K ≠ I → K ≠ J → D.t K = 0 := by
  obtain ⟨D, h1, h2, h3, h4, h5, -⟩ := exists_deSitter_O5_O7
  exact ⟨D, h1, by rw [h2]; norm_num, _, _, by decide, h3, h4, h5⟩

end QGdSEx
#print axioms QGdSEx.exists_point
#print axioms QGdSEx.exists_deSitter_O5_O7
#print axioms QGdSEx.exists_deSitter_two_sets
