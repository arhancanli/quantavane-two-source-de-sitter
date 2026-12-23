import QGdSTwChk
import QGdSTwLift
import QGdSTwNewtonC

/-! # Theorem 1 (c): a de Sitter solution whose only sources are O5-planes along `e₄ e₆` and D7-branes along `e₁ e₂ e₃ e₆`

The tables are written by gen/gen_bc.py. Entry `(c, i)` is `c * y i`; `y 0 = 1`, `y 1, …, y 22` are the unknowns of the
Newton argument, `y 23 = t₄` (O5) and `y 24 = t₆` (D7). -/

namespace QGdSTw
open Finset QGdS QGdSTo QGdSEx
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- T-dual along `e₆` of the point of `QGdSTwNewtonC`: O5-planes along `e₄ e₆`, D7-branes along `e₁ e₂ e₃ e₆` -/
def cC : Data where
  cf := ![[(24, (1, 4))], [], [], [(17, (1, 1)), (18, (1, 2)), (20, (1, 3))], [], [(6, (1, 7)), (17, (1, 6)), (18, (1, 8)), (20, (1, 9))]]
  cH := [(21, (1, 5))]
  c1 := [(1, (-1, 11)), (2, (-1, 14)), (4, (-1, 16))]
  c3 := [(11, (-1, 19)), (13, (-1, 21)), (14, (-1, 22)), (38, (-1, 12)), (49, (-1, 10)), (50, (-1, 13)), (52, (-1, 15))]
  c5 := [(47, (-1, 17)), (59, (-1, 18)), (61, (-1, 20))]
  t1 := (1, 23)
  t2 := (1, 24)
  I1 := {3, 5}
  I2 := {0, 1, 2, 5}
  e1 := -1
  e2 := -1
  w2 := 4

/-- basis of the span of all equations; each polynomial has the coefficient 1 at its pivot, no other one contains the pivot -/
def cCE : List ((ℕ × ℕ) × Mon) := [
  ((0, 23), [(1, 0, 23), (1, 1, 22), (-1, 2, 21), (1, 3, 19), (1, 5, 14), (1, 6, 12), (1, 7, 10)]),
  ((0, 24), [(1, 0, 24), (1, 4, 11)]),
  ((1, 2), [(1, 1, 2), (1, 6, 8), (1, 10, 13), (1, 11, 14), (1, 21, 22)]),
  ((1, 3), [(1, 1, 3), (1, 6, 9), (1, 10, 15), (1, 11, 16), (-1, 19, 22)]),
  ((1, 5), [(1, 1, 5), (-1, 10, 20), (-1, 11, 21), (-1, 14, 22)]),
  ((1, 6), [(1, 1, 6), (1, 2, 8), (1, 3, 9), (-1, 12, 22)]),
  ((1, 10), [(1, 1, 10), (1, 2, 13), (1, 3, 15), (-1, 5, 20), (-1, 7, 22)]),
  ((2, 3), [(1, 2, 3), (1, 8, 9), (1, 13, 15), (1, 14, 16), (1, 18, 20), (1, 19, 21)]),
  ((3, 5), [(1, 3, 5), (1, 12, 17), (-1, 13, 18), (-1, 14, 19), (-1, 15, 20), (-1, 16, 21)]),
  ((5, 6), [(1, 5, 6), (-1, 12, 14), (1, 17, 19)]),
  ((5, 9), [(1, 5, 9), (-1, 17, 22)]),
  ((7, 8), [(1, 7, 8), (1, 12, 13), (-1, 17, 18)]),
  ((7, 9), [(1, 7, 9), (1, 12, 15), (-1, 17, 20)]),
  ((10, 11), [(1, 10, 11), (1, 13, 14), (1, 15, 16), (1, 18, 19), (1, 20, 21)]),
  ((10, 18), [(1, 10, 18), (1, 11, 19), (-1, 16, 22)]),
  ((12, 16), [(1, 12, 16), (-1, 17, 21)]),
  ((10, 10), [(8, 0, 0), (1, 1, 22), (-1, 2, 21), (1, 3, 19), (1, 5, 5), (1, 5, 14), (1, 6, 12), (1, 7, 10), (1, 10, 10), (1, 12, 12), (1, 13, 13), (1, 15, 15), (2, 17, 17), (2, 18, 18), (1, 19, 19), (2, 20, 20), (1, 21, 21), (1, 22, 22)]),
  ((1, 4), [(-6, 0, 0), (1, 1, 4), (1, 4, 4), (1, 4, 11)]),
  ((1, 1), [(-2, 0, 0), (1, 1, 1), (-1, 4, 4), (-1, 4, 11), (1, 5, 5), (1, 6, 6), (-1, 12, 12), (-1, 13, 13), (-1, 14, 14), (-1, 15, 15), (-1, 16, 16), (-1, 22, 22)]),
  ((2, 2), [(-4, 0, 0), (1, 2, 2), (-1, 5, 5), (-1, 6, 6), (-1, 9, 9), (1, 12, 12), (1, 13, 13), (1, 14, 14), (-1, 20, 20), (-1, 21, 21)]),
  ((3, 3), [(4, 0, 0), (1, 3, 3), (1, 9, 9), (1, 15, 15), (1, 16, 16), (-1, 17, 17), (-1, 18, 18), (-1, 19, 19)]),
  ((11, 11), [(-4, 0, 0), (1, 4, 11), (-1, 5, 5), (1, 11, 11), (1, 14, 14), (1, 16, 16), (-1, 17, 17), (-1, 18, 18), (-1, 20, 20)]),
  ((8, 8), [(8, 0, 0), (1, 6, 6), (1, 8, 8), (1, 9, 9), (-1, 12, 12), (-1, 17, 17)]),
  ((7, 7), [(-2, 0, 0), (1, 1, 22), (-1, 2, 21), (1, 3, 19), (1, 5, 5), (1, 5, 14), (1, 6, 12), (1, 7, 7), (1, 7, 10), (1, 12, 12), (2, 17, 17), (1, 18, 18), (1, 19, 19), (1, 20, 20), (1, 21, 21), (1, 22, 22)])]
/-- each polynomial of `cCE`, times the first number, as a combination of the 24 equations -/
def cCS : List (ℤ × List ℤ) := [
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (4, [-6, -3, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-2, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [2, 1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (2, [4, 2, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

def cCT1 : Quad 22 := [(-1, 0, 21), (1, 1, 20), (-1, 2, 18), (-1, 4, 13), (-1, 5, 11), (-1, 6, 9)]
def cCT2 : Quad 22 := [(-1, 3, 10)]

theorem cC_span : chkS (rawL QGdSTw.eqL (![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) cCT1 cCT2) cCS cCE = true := by decide +kernel
theorem cC_jac : ∀ e i, chk 1 cCE (cC.rJac e (W3 i 0) (W3 i 1) (W3 i 2)) = true := by decide +kernel
theorem cC_un : ∀ b, chk 1 cCE (cC.rUn b) = true := by decide +kernel
theorem cC_L1 : chk 1 cCE cC.rL1 = true := by decide +kernel
theorem cC_L2 : chk 1 cCE cC.rL2 = true := by decide +kernel
theorem cC_ein : ∀ x z, chk 1 cCE (cC.rEin x z) = true := by decide +kernel
theorem cC_dH : ∀ i, chk 1 cCE (cC.rd cC.H (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true := by decide +kernel
theorem cC_b1 : ∀ i, chk 1 cCE (cC.rB1 i) = true := by decide +kernel
theorem cC_b3 : ∀ i, chk 1 cCE (cC.rB3 i) = true := by decide +kernel
theorem cC_b5 : chk 1 cCE cC.rB5 = true := by decide +kernel
theorem cC_kb : ∀ i j, chk 1 cCE (cC.rKB i j) = true := by decide +kernel
theorem cC_k1 : ∀ i j, chk 1 cCE (cC.rK1 i j) = true := by decide +kernel
theorem cC_k3 : ∀ i, chk 1 cCE (cC.rK3 (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true := by decide +kernel
theorem cC_c0 : chk 1 cCE cC.rC0 = true := by decide +kernel
theorem cC_pf : ∀ a b c, Odd (legs cC.I1 ![a, b, c]) → (cC.f a b c).1 = 0 := by decide +kernel
theorem cC_pH : ∀ i, Odd (legs cC.I1 (W3 i) + 1) → (cC.H (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0 := by decide +kernel
theorem cC_p1 : ∀ a, Odd (legs cC.I1 ![a] + 1) → (cC.F1 a).1 = 0 := by decide +kernel
theorem cC_p3 : ∀ i, Odd (legs cC.I1 (W3 i) + 0) → (cC.F3 (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0 := by decide +kernel
theorem cC_p5 : ∀ i, Odd (legs cC.I1 (W5 i) + 1) → (cC.F5 (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4)).1 = 0 := by
  decide +kernel

/-- All finite checks. -/
theorem cC_ok : cC.OK 1 cCE where
  d0 := by decide
  ne := by decide
  u1 := by decide
  u2 := by decide
  c1 := by decide
  c2 := by decide
  w2 := by decide
  s1 := by decide
  s2 := by decide
  pf := cC_pf
  pH := cC_pH
  p1 := cC_p1
  p3 := cC_p3
  p5 := cC_p5
  jac := cC_jac
  un := cC_un
  L1 := cC_L1
  L2 := cC_L2
  ein := cC_ein
  dH := cC_dH
  b1 := cC_b1
  b3 := cC_b3
  b5 := cC_b5
  kb := cC_kb
  k1 := cC_k1
  k3 := cC_k3
  c0 := cC_c0

/-- **Theorem 1 (c), equations.** In four dimensions (`6 = 10 - d`) the equations of type IIB supergravity with constant
dilaton, constant fluxes on a unimodular Lie algebra and smeared sources have a de Sitter solution, `Λ = 1`, whose only
sources are O5-planes along `e₄ e₆` and D7-branes along `e₁ e₂ e₃ e₆`, with positive and with negative charge.
Only the projection of the O5-planes is imposed. -/
theorem exists_deSitter_O5_D7 : ∃ D : Config 6, D.IsSolution ∧ D.Λ = 1 ∧ 0 < D.t {3, 5} ∧ D.t {0, 1, 2, 5} < 0 ∧
    (∀ I, I ≠ {3, 5} → I ≠ {0, 1, 2, 5} → D.t I = 0) ∧ (∀ I, D.O I ↔ I = {3, 5}) := by
  obtain ⟨y, hb, h⟩ := QGdSTw.exists_raw
  have b3 : y 3 < 0 := by
    have := (abs_le.1 (hb 3)).2
    rw [show ((QGdSTw.eqX 3 : ℤ) : ℝ) = ((-694140 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have b10 : y 10 < 0 := by
    have := (abs_le.1 (hb 10)).2
    rw [show ((QGdSTw.eqX 10 : ℤ) : ℝ) = ((-425332 : ℤ) : ℝ) from rfl] at this
    push_cast at this; linarith
  have h6 : qf cCT2 y < 0 := by
    simp only [qf, cCT2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast; linarith [mul_pos_of_neg_of_neg b3 b10]
  exact cC_ok.exists_config (by decide) y (100000 : ℤ) (by norm_num) _ QGdSTw.eqc (by decide +kernel) h cC_span h6

end QGdSTw
#print axioms QGdSTw.exists_deSitter_O5_D7
