import QGdSTwChk
import QGdSTwLift
import QGdSToNewton

/-! # Theorem 1 (b): a de Sitter solution whose only sources are O5-planes along `e₃ e₄` and D5-branes along `e₁ e₂`

The tables are written by gen/gen_bc.py. Entry `(c, i)` is `c * y i`; `y 0 = 1`, `y 1, …, y 20` are the unknowns of the
Newton argument, `y 21 = t₄` (O5) and `y 22 = t₆` (D5). -/

namespace QGdSTw
open Finset QGdS QGdSTo QGdSEx
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- T-dual along `e₂` of the point of `QGdSToNewton`, with `e₂` and `e₃` exchanged: O5-planes along `e₃ e₄`, D5-branes along `e₁ e₂` -/
def cB : Data where
  cf := ![[(24, (1, 4))], [], [(17, (-1, 6)), (34, (1, 9)), (48, (1, 10))], [(17, (1, 1)), (18, (1, 2)), (48, (1, 3))], [], []]
  cH := [(19, (1, 7)), (28, (1, 5)), (35, (1, 8))]
  c1 := [(16, (1, 13)), (32, (1, 14))]
  c3 := [(11, (-1, 17)), (21, (1, 11)), (22, (1, 15)), (25, (-1, 18)), (37, (1, 12)), (38, (1, 16)), (41, (-1, 19)), (42, (1, 20))]
  c5 := []
  t1 := (1, 21)
  t2 := (1, 22)
  I1 := {2, 3}
  I2 := {0, 1}
  e1 := 1
  e2 := 1
  w2 := 2

/-- basis of the span of all equations; each polynomial has the coefficient 1 at its pivot, no other one contains the pivot -/
def cBE : List ((ℕ × ℕ) × Mon) := [
  ((0, 21), [(1, 0, 21), (1, 1, 20), (1, 2, 19), (-1, 3, 17), (-1, 6, 16), (1, 7, 14), (-1, 8, 13), (1, 9, 11)]),
  ((0, 22), [(1, 0, 22), (1, 4, 12), (1, 5, 14)]),
  ((1, 2), [(1, 1, 2), (1, 11, 15), (1, 12, 16), (-1, 19, 20)]),
  ((1, 3), [(1, 1, 3), (-1, 6, 10), (1, 17, 20)]),
  ((1, 6), [(1, 1, 6), (-1, 3, 10), (-1, 11, 18), (-1, 12, 19), (1, 16, 20)]),
  ((1, 7), [(1, 1, 7), (-1, 14, 20)]),
  ((1, 11), [(1, 1, 11), (1, 2, 15), (-1, 6, 18), (-1, 9, 20)]),
  ((2, 3), [(1, 2, 3), (1, 17, 19)]),
  ((2, 7), [(1, 2, 7), (-1, 13, 18), (-1, 14, 19)]),
  ((4, 5), [(1, 4, 5), (-1, 8, 9), (-1, 11, 13), (-1, 12, 14)]),
  ((4, 8), [(1, 4, 8), (1, 5, 9)]),
  ((6, 7), [(1, 6, 7), (1, 13, 15), (1, 14, 16)]),
  ((7, 8), [(1, 7, 8), (1, 11, 12), (1, 13, 14), (1, 15, 16), (1, 18, 19)]),
  ((9, 10), [(1, 9, 10), (-1, 17, 18)]),
  ((11, 11), [(4, 0, 0), (1, 1, 20), (1, 2, 19), (-1, 3, 17), (1, 4, 12), (1, 5, 14), (-1, 6, 16), (1, 7, 14), (-1, 8, 13), (1, 9, 11), (1, 11, 11), (1, 12, 12), (1, 13, 13), (1, 14, 14), (1, 15, 15), (1, 16, 16), (1, 17, 17), (1, 18, 18), (1, 19, 19), (1, 20, 20)]),
  ((1, 4), [(-4, 0, 0), (1, 1, 4), (1, 1, 20), (1, 2, 19), (-1, 3, 17), (1, 4, 4), (1, 4, 12), (1, 5, 14), (1, 6, 6), (-1, 6, 16), (1, 7, 14), (-1, 8, 13), (1, 9, 9), (1, 9, 11), (1, 10, 10), (1, 13, 13), (1, 14, 14), (1, 17, 17), (1, 18, 18), (1, 19, 19), (1, 20, 20)]),
  ((1, 1), [(-8, 0, 0), (1, 1, 1), (-1, 1, 20), (-1, 2, 19), (1, 3, 17), (-1, 4, 4), (-1, 4, 12), (-1, 5, 14), (1, 6, 16), (-1, 7, 14), (1, 8, 13), (-1, 9, 9), (-1, 9, 11), (-1, 10, 10), (-1, 13, 13), (-1, 14, 14), (-1, 15, 15), (-1, 16, 16), (-1, 17, 17), (-1, 18, 18), (-1, 19, 19), (-2, 20, 20)]),
  ((2, 2), [(-4, 0, 0), (1, 2, 2), (-1, 6, 6), (-1, 10, 10), (1, 15, 15), (1, 16, 16), (-1, 18, 18), (-1, 19, 19)]),
  ((3, 3), [(8, 0, 0), (1, 3, 3), (1, 10, 10), (-1, 17, 17)]),
  ((5, 5), [(-2, 0, 0), (-1, 1, 20), (-1, 2, 19), (1, 3, 17), (1, 5, 5), (-1, 6, 6), (1, 6, 16), (-1, 7, 14), (1, 8, 13), (-1, 9, 9), (-1, 9, 11), (-1, 10, 10), (-1, 13, 13), (-1, 14, 14), (-1, 17, 17), (-1, 18, 18), (-1, 19, 19), (-1, 20, 20)]),
  ((7, 7), [(12, 0, 0), (-1, 4, 12), (-1, 5, 14), (1, 6, 6), (1, 7, 7), (1, 10, 10), (-1, 12, 12), (-1, 14, 14), (-1, 16, 16), (1, 18, 18)]),
  ((8, 8), [(-6, 0, 0), (1, 1, 20), (1, 2, 19), (-1, 3, 17), (1, 4, 12), (1, 5, 14), (-1, 6, 16), (1, 7, 14), (1, 8, 8), (-1, 8, 13), (1, 9, 9), (1, 9, 11), (1, 12, 12), (1, 14, 14), (1, 16, 16), (1, 17, 17), (1, 19, 19), (1, 20, 20)])]
/-- each polynomial of `cBE`, times the first number, as a combination of the 22 equations -/
def cBS : List (ℤ × List ℤ) := [
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (1, [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4, [-4, -3, -1, 0, 0, 0, -3, 0, -1, 0, 0, -2, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-4, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-2, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [6, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-3, -2, -1, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0])]

def cBT1 : Quad 20 := [(-1, 0, 19), (-1, 1, 18), (1, 2, 16), (1, 5, 15), (-1, 6, 13), (1, 7, 12), (-1, 8, 10)]
def cBT2 : Quad 20 := [(-1, 3, 11), (-1, 4, 13)]

theorem cB_span : chkS (rawL QGdSTo.eqL (![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) cBT1 cBT2) cBS cBE = true := by decide +kernel
theorem cB_jac : ∀ e i, chk 1 cBE (cB.rJac e (W3 i 0) (W3 i 1) (W3 i 2)) = true := by decide +kernel
theorem cB_un : ∀ b, chk 1 cBE (cB.rUn b) = true := by decide +kernel
theorem cB_L1 : chk 1 cBE cB.rL1 = true := by decide +kernel
theorem cB_L2 : chk 1 cBE cB.rL2 = true := by decide +kernel
theorem cB_ein : ∀ x z, chk 1 cBE (cB.rEin x z) = true := by decide +kernel
theorem cB_dH : ∀ i, chk 1 cBE (cB.rd cB.H (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true := by decide +kernel
theorem cB_b1 : ∀ i, chk 1 cBE (cB.rB1 i) = true := by decide +kernel
theorem cB_b3 : ∀ i, chk 1 cBE (cB.rB3 i) = true := by decide +kernel
theorem cB_b5 : chk 1 cBE cB.rB5 = true := by decide +kernel
theorem cB_kb : ∀ i j, chk 1 cBE (cB.rKB i j) = true := by decide +kernel
theorem cB_k1 : ∀ i j, chk 1 cBE (cB.rK1 i j) = true := by decide +kernel
theorem cB_k3 : ∀ i, chk 1 cBE (cB.rK3 (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true := by decide +kernel
theorem cB_c0 : chk 1 cBE cB.rC0 = true := by decide +kernel
theorem cB_pf : ∀ a b c, Odd (legs cB.I1 ![a, b, c]) → (cB.f a b c).1 = 0 := by decide +kernel
theorem cB_pH : ∀ i, Odd (legs cB.I1 (W3 i) + 1) → (cB.H (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0 := by decide +kernel
theorem cB_p1 : ∀ a, Odd (legs cB.I1 ![a] + 1) → (cB.F1 a).1 = 0 := by decide +kernel
theorem cB_p3 : ∀ i, Odd (legs cB.I1 (W3 i) + 0) → (cB.F3 (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0 := by decide +kernel
theorem cB_p5 : ∀ i, Odd (legs cB.I1 (W5 i) + 1) → (cB.F5 (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4)).1 = 0 := by
  decide +kernel

/-- All finite checks. -/
theorem cB_ok : cB.OK 1 cBE where
  d0 := by decide
  ne := by decide
  u1 := by decide
  u2 := by decide
  c1 := by decide
  c2 := by decide
  w2 := by decide
  s1 := by decide
  s2 := by decide
  pf := cB_pf
  pH := cB_pH
  p1 := cB_p1
  p3 := cB_p3
  p5 := cB_p5
  jac := cB_jac
  un := cB_un
  L1 := cB_L1
  L2 := cB_L2
  ein := cB_ein
  dH := cB_dH
  b1 := cB_b1
  b3 := cB_b3
  b5 := cB_b5
  kb := cB_kb
  k1 := cB_k1
  k3 := cB_k3
  c0 := cB_c0

/-- **Theorem 1 (b), equations.** In four dimensions (`6 = 10 - d`) the equations of type IIB supergravity with constant
dilaton, constant fluxes on a unimodular Lie algebra and smeared sources have a de Sitter solution, `Λ = 1`, whose only
sources are O5-planes along `e₃ e₄` and D5-branes along `e₁ e₂`, with positive and with negative charge.
Only the projection of the O5-planes is imposed. -/
theorem exists_deSitter_O5_D5 : ∃ D : Config 6, D.IsSolution ∧ D.Λ = 1 ∧ 0 < D.t {2, 3} ∧ D.t {0, 1} < 0 ∧
    (∀ I, I ≠ {2, 3} → I ≠ {0, 1} → D.t I = 0) ∧ (∀ I, D.O I ↔ I = {2, 3}) := by
  obtain ⟨y, hb, h⟩ := QGdSTo.exists_raw
  have b3 : y 3 < 0 := by
    have := (abs_le.1 (hb 3)).2
    rw [show ((QGdSTo.eqX 3 : ℤ) : ℝ) = ((-68494 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have b4 : y 4 < 0 := by
    have := (abs_le.1 (hb 4)).2
    rw [show ((QGdSTo.eqX 4 : ℤ) : ℝ) = ((-7574 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have b11 : y 11 < 0 := by
    have := (abs_le.1 (hb 11)).2
    rw [show ((QGdSTo.eqX 11 : ℤ) : ℝ) = ((-42171 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have b13 : y 13 < 0 := by
    have := (abs_le.1 (hb 13)).2
    rw [show ((QGdSTo.eqX 13 : ℤ) : ℝ) = ((-6475 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have h6 : qf cBT2 y < 0 := by
    simp only [qf, cBT2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast; linarith [mul_pos_of_neg_of_neg b3 b11, mul_pos_of_neg_of_neg b4 b13]
  exact cB_ok.exists_config (by decide) y (10000 : ℤ) (by norm_num) _ QGdSTo.eqc (by decide +kernel) h cB_span h6

end QGdSTw
#print axioms QGdSTw.exists_deSitter_O5_D5
