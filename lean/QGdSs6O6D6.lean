import QGdSs6Chk
import QGdSToNewton

/-! # A de Sitter solution whose only sources are O6-planes along `e₁ e₂ e₃` and D6-branes along `e₃ e₄ e₅`

Written by gen/gen_s6.py. Indices in Lean are the paper's minus one. The ansatz (CLAIM.md of the class `s₆`, Section 1) with `r = -1/2`; Newton unknowns
`a = A/2, c = C/2, u = sA, v = sC, F₀, p₁, p₃, h, k, m`, ten quadratic equations (S1) to (S9) and `a v = c u`. In the tables an entry `(c, i)` is
`c * y i`, with `y 0 = 1`, `y 1, …, y 10` the Newton unknowns, `y 11 = t` (O6), `y 12 = -T` (D6). -/

namespace QGdSs6
open Finset QGdS QGdSTo QGdSTw QGdSEx
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-! ## The zero -/

/-- quadratic parts of the ten equations, in the order (S1), …, (S9), `a v = c u` -/
def sL : Fin 10 → Quad 10 := ![
    [(5, 1, 1), (-1, 6, 6), (-2, 9, 9)],
    [(1, 0, 0), (-1, 3, 3), (-1, 5, 5), (-1, 9, 9)],
    [(6, 0, 3), (1, 3, 3), (1, 9, 9)],
    [(-1, 4, 4), (1, 7, 7), (1, 8, 8), (2, 9, 9)],
    [(6, 0, 5), (1, 1, 6), (-1, 4, 4), (-1, 4, 7), (1, 4, 8), (-2, 5, 5), (-1, 6, 6)],
    [(6, 0, 0), (4, 0, 3), (-2, 0, 5), (3, 1, 1), (-3, 1, 6), (1, 4, 7), (1, 4, 8), (1, 7, 7), (-1, 8, 8)],
    [(2, 0, 7), (-1, 0, 8), (1, 4, 5)],
    [(2, 1, 7), (1, 1, 8), (2, 3, 9), (1, 4, 6)],
    [(-1, 3, 6), (1, 4, 9)],
    [(1, 0, 3), (-1, 1, 2)]]
/-- constants -/
def sc0 : Fin 10 → ℤ := ![-2, -4, -2, 6, -4, 0, 0, 0, 0, 0]
/-- constants, times `10000^2` -/
def sc : Fin 10 → ℤ := ![-200000000, -400000000, -200000000, 600000000, -400000000, 0, 0, 0, 0, 0]
/-- centre, times `10000` -/
def sX : Fin 10 → ℤ := ![36685, 15032, 2207, 904, 67508, 30738, 30488, -48382, -40201, 408]
/-- Jacobian at the centre, times `10000` -/
def sJ : Fin 10 → Fin 10 → ℤ := ![
    ![0, 150320, 0, 0, 0, 0, -60976, 0, 0, -1632],
    ![73370, 0, 0, -1808, 0, -61476, 0, 0, 0, -816],
    ![5424, 0, 0, 221918, 0, 0, 0, 0, 0, 816],
    ![0, 0, 0, 0, -135016, 0, 0, -96764, -80402, 1632],
    ![184428, 30488, 0, 0, -126835, 97158, -45944, -67508, 67508, 0],
    ![382360, -1272, 0, 146740, -88583, -73370, -45096, -29256, 147910, 0],
    ![-56563, 0, 0, 0, 30738, 67508, 0, 73370, -36685, 0],
    ![0, -136965, 0, 816, 30488, 0, 67508, 30064, 15032, 1808],
    ![0, 0, 0, -30488, 408, 0, -904, 0, 0, 67508],
    ![904, -2207, -15032, 36685, 0, 0, 0, 0, 0, 0]]
/-- approximate inverse of the Jacobian -/
def sC : Fin 10 → Fin 10 → ℤ := ![
    ![-13, 260, 53, -48, 107, -76, 0, 11, 3, 0],
    ![346, 44, 20, 49, 35, -32, -45, 314, -1, 0],
    ![-51, -6, 107, -7, -5, 5, 7, -46, -1, -665],
    ![0, -6, 44, 1, -3, 2, 0, 0, -1, 0],
    ![-205, 426, 126, -183, 182, -182, -72, -183, 8, 0],
    ![-15, 147, 61, -57, 128, -91, 0, 13, 2, 0],
    ![688, 109, 50, 121, 86, -79, -110, 775, -6, 0],
    ![164, -295, -108, 115, -165, 159, 142, 141, -5, 0],
    ![147, -361, -80, 45, -107, 115, -50, 137, -5, 0],
    ![11, -4, 20, 3, -1, 1, -1, 11, 148, 0]]

theorem numJ : ∀ j p, jz (sL j) sX p = sJ j p := by decide +kernel
theorem num1 : ∀ i, 2 * |∑ j, sC i j * (sc j + qz (sL j) sX)| ≤ 10000000 * 2 := by decide +kernel
theorem num2 : ∀ i, 2 * (∑ p, |(if i = p then 10000000 else 0) - ∑ j, sC i j * sJ j p|
    + ∑ j, |sC i j| * (2 * 2 * wt (sL j))) ≤ 10000000 := by decide +kernel

/-- An exact real solution of the ten equations within `2/10000` of the centre. -/
theorem exists_raw : ∃ y : Fin 10 → ℝ, (∀ i, |y i - sX i| ≤ ((2 : ℤ) : ℝ)) ∧ ∀ j, (sc j : ℝ) + qf (sL j) y = 0 :=
  QGdSTo.newton' sL sc sX sC sJ 10000000 2 (by norm_num) (by norm_num) numJ num1 num2

/-! ## The configuration -/

/-- O6-planes along `e₁ e₂ e₃`, D6-branes along `e₃ e₄ e₅`; `F₂ = -p₁ (e¹⁴ + e²⁵) - p₃ e³⁶`, `H = h e⁴⁵⁶ + k e¹²⁶ + m (e²³⁴ - e¹³⁵)`, `F₀`. -/
def cS : DatA where
  cf := ![[(6, (-1, 3)), (48, (2, 1))], [(5, (1, 3)), (40, (-2, 1))], [(3, (1, 2)), (24, (2, 2))], [(20, (1, 3)), (34, (1, 1))], [(12, (-1, 3)), (33, (-1, 1))], [(10, (1, 4)), (17, (-1, 4))]]
  cH := [(14, (1, 10)), (21, (-1, 10)), (35, (1, 9)), (56, (1, 8))]
  c1 := []
  c3 := []
  c5 := []
  t1 := (1, 11)
  t2 := (1, 12)
  I1 := {0, 1, 2}
  I2 := {2, 3, 4}
  e1 := 1
  e2 := -1
  w2 := 3
  c0 := (1, 5)
  c2 := [(9, (-1, 6)), (18, (-1, 6)), (36, (-1, 7))]

/-- basis of the span of all equations; each polynomial has the coefficient 360 at its pivot, no other one contains the pivot -/
def cSE : List ((ℕ × ℕ) × Mon) := [
  ((0, 11), [(360, 0, 11), (-960, 4, 4), (-1096, 5, 5), (-1440, 6, 6), (-288, 7, 7), (736, 8, 8), (1096, 9, 9), (656, 10, 10)]),
  ((0, 12), [(360, 0, 12), (960, 4, 4), (496, 5, 5), (720, 6, 6), (-72, 7, 7), (-496, 8, 8), (-856, 9, 9), (-176, 10, 10)]),
  ((1, 4), [(360, 1, 4), (60, 4, 4), (-20, 5, 5), (20, 8, 8), (20, 9, 9), (100, 10, 10)]),
  ((1, 6), [(360, 1, 6), (120, 4, 4), (-13, 5, 5), (-45, 5, 8), (90, 5, 9), (-54, 7, 7), (-32, 8, 8), (-77, 9, 9), (38, 10, 10)]),
  ((1, 8), [(360, 1, 8), (-180, 1, 9), (180, 5, 6)]),
  ((2, 3), [(360, 2, 3), (60, 4, 4), (-20, 5, 5), (20, 8, 8), (20, 9, 9), (100, 10, 10)]),
  ((2, 7), [(360, 2, 7), (-720, 4, 4), (-522, 5, 5), (-90, 5, 8), (-180, 5, 9), (-720, 6, 6), (-36, 7, 7), (432, 8, 8), (702, 9, 9), (252, 10, 10)]),
  ((2, 8), [(360, 2, 8), (180, 2, 9), (360, 4, 10), (180, 5, 7)]),
  ((4, 7), [(360, 4, 7), (-360, 5, 10)]),
  ((0, 0), [(360, 0, 0), (-60, 5, 5), (60, 8, 8), (60, 9, 9), (120, 10, 10)]),
  ((1, 1), [(360, 1, 1), (-360, 4, 4), (-240, 5, 5), (-360, 6, 6), (240, 8, 8), (240, 9, 9), (120, 10, 10)]),
  ((2, 2), [(360, 2, 2), (-24, 5, 5), (-72, 7, 7), (24, 8, 8), (24, 9, 9), (-96, 10, 10)])]
/-- each polynomial of `cSE`, times the first number, as a combination of the ten equations and the definitions of the two charges -/
def cSS : List (ℤ × List ℤ) := [
  (1, [108, 1080, 120, 916, 180, -180, 0, 0, 0, 0, -360, 0]),
  (1, [-108, -1080, -120, -676, 180, 180, 0, 0, 0, 0, 0, -360]),
  (1, [0, 0, 60, 20, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, [-27, -270, -30, -109, 135, 45, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0]),
  (1, [0, 0, 60, 20, 0, 0, 0, 0, 0, -360, 0, 0]),
  (1, [81, 810, 90, 567, -45, -135, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, -360, 0, 0, 0]),
  (1, [0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 360, 0, 240, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [72, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0])]
def cST1 : Quad 10 := [(4, 0, 5), (2, 1, 6), (-1, 4, 7)]
def cST2 : Quad 10 := [(2, 0, 5), (-1, 1, 6), (1, 4, 8)]

theorem cS_span : chkS (rawL sL sc0 cST1 cST2) cSS cSE = true := by decide +kernel
theorem cS_jac : ∀ e i, chk 360 cSE (cS.rJac e (W3 i 0) (W3 i 1) (W3 i 2)) = true := by decide +kernel
theorem cS_un : ∀ b, chk 360 cSE (cS.rUn b) = true := by decide +kernel
theorem cS_L1 : chk 360 cSE cS.aL1 = true := by decide +kernel
theorem cS_L2 : chk 360 cSE cS.aL2 = true := by decide +kernel
theorem cS_ein : ∀ x z, chk 360 cSE (cS.aE x z) = true := by decide +kernel
theorem cS_dH : ∀ i, chk 360 cSE (cS.rd cS.H (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true := by decide +kernel
theorem cS_b2 : ∀ i, chk 360 cSE (cS.aB2 i) = true := by decide +kernel
theorem cS_b4 : ∀ i, chk 360 cSE (cS.aW (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4)) = true := by decide +kernel
theorem cS_kb : ∀ i j, chk 360 cSE (cS.aKB i j) = true := by decide +kernel
theorem cS_kc : ∀ i, chk 360 cSE (cS.aKC i) = true := by decide +kernel
theorem cS_pf : ∀ a b c, Odd (legs cS.I1 ![a, b, c]) → (cS.f a b c).1 = 0 := by decide +kernel
theorem cS_pH : ∀ i, Odd (legs cS.I1 (W3 i) + 1) → (cS.H (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0 := by decide +kernel
theorem cS_p2 : ∀ i, Odd (legs cS.I1 (W2 i) + 1) → (cS.F2 (W2 i 0) (W2 i 1)).1 = 0 := by decide +kernel

/-- All finite checks. -/
theorem cS_ok : cS.OK 360 cSE where
  d0 := by decide
  ne := by decide
  u1 := by decide
  u2 := by decide
  c1 := by decide
  c2 := by decide
  s1 := by decide
  s2 := by decide
  pf := cS_pf
  pH := cS_pH
  p2 := cS_p2
  jac := cS_jac
  un := cS_un
  L1 := cS_L1
  L2 := cS_L2
  ein := cS_ein
  dH := cS_dH
  b2 := cS_b2
  b4 := cS_b4
  kb := cS_kb
  kc := cS_kc

/-- The solution as a point of the tables, with the signs and the relation `(A/2) (sC) = (C/2) (sA)`. -/
theorem exists_point : ∃ y : ℕ → ℝ, 0 < y 1 ∧ 0 < y 3 ∧ 0 < y 4 ∧ y 1 * y 4 = y 2 * y 3 ∧ (cS.cfgA y).IsSolution ∧
    (cS.cfgA y).Λ = 1 ∧ 0 < (cS.cfgA y).t {0, 1, 2} ∧ (cS.cfgA y).t {2, 3, 4} < 0 ∧
    (∀ I, I ≠ {0, 1, 2} → I ≠ {2, 3, 4} → (cS.cfgA y).t I = 0) ∧ (∀ I, (cS.cfgA y).O I ↔ I = {0, 1, 2}) := by
  obtain ⟨y, hb, h⟩ := exists_raw
  have b : ∀ i, (sX i : ℝ) - 2 ≤ y i ∧ y i ≤ sX i + 2 := fun i => by
    have := abs_le.1 (hb i); push_cast at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6; have b8 := b 8
  rw [show ((sX 0 : ℤ) : ℝ) = ((36685 : ℤ) : ℝ) from rfl] at b0
  rw [show ((sX 1 : ℤ) : ℝ) = ((15032 : ℤ) : ℝ) from rfl] at b1
  rw [show ((sX 2 : ℤ) : ℝ) = ((2207 : ℤ) : ℝ) from rfl] at b2
  rw [show ((sX 3 : ℤ) : ℝ) = ((904 : ℤ) : ℝ) from rfl] at b3
  rw [show ((sX 4 : ℤ) : ℝ) = ((67508 : ℤ) : ℝ) from rfl] at b4
  rw [show ((sX 5 : ℤ) : ℝ) = ((30738 : ℤ) : ℝ) from rfl] at b5
  rw [show ((sX 6 : ℤ) : ℝ) = ((30488 : ℤ) : ℝ) from rfl] at b6
  rw [show ((sX 8 : ℤ) : ℝ) = ((-40201 : ℤ) : ℝ) from rfl] at b8
  push_cast at b0 b1 b2 b3 b4 b5 b6 b8
  -- `-T = 2 a p₁ - c p₃ + F₀ k < 0`
  have m1 : y 0 * y 5 ≤ (36685 + 2) * (30738 + 2) := mul_le_mul b0.2 b5.2 (by linarith) (by norm_num)
  have m2 : (15032 - 2) * (30488 - 2) ≤ y 1 * y 6 := mul_le_mul b1.1 b6.1 (by norm_num) (by linarith)
  have m3 : (67508 - 2) * (-(-40201) - 2) ≤ y 4 * -y 8 := mul_le_mul b4.1 (by linarith [b8.2]) (by norm_num) (by linarith)
  have h6 : qf cST2 y < 0 := by
    simp only [qf, cST2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast; norm_num at m1 m2 m3; linarith
  have l : y 0 * y 3 = y 1 * y 2 := by
    have h9 : ((0 : ℤ) : ℝ) + qf [(1, 0, 3), (-1, 1, 2)] y = 0 := h 9
    simp only [qf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h9
    push_cast at h9; linarith
  obtain ⟨z, hz, H⟩ := cS_ok.exists_point (by decide) y (10000 : ℤ) (by norm_num) sc0 sc (by decide +kernel) h cS_span h6
  have z1 : z 1 = y 0 / ((10000 : ℤ) : ℝ) := hz 0
  have z2 : z 2 = y 1 / ((10000 : ℤ) : ℝ) := hz 1
  have z3 : z 3 = y 2 / ((10000 : ℤ) : ℝ) := hz 2
  have z4 : z 4 = y 3 / ((10000 : ℤ) : ℝ) := hz 3
  refine ⟨z, ?_, ?_, ?_, ?_, H⟩
  · rw [z1]; exact div_pos (by linarith) (by norm_num)
  · rw [z3]; exact div_pos (by linarith) (by norm_num)
  · rw [z4]; exact div_pos (by linarith) (by norm_num)
  · rw [z1, z2, z3, z4, div_mul_div_comm, div_mul_div_comm, l]

/-- **Class `s₆`.** In four dimensions (`6 = 10 - d`) the equations of massive type IIA supergravity with constant dilaton, constant
fluxes on a unimodular Lie algebra and smeared sources have a de Sitter solution, `Λ = 1`, whose only sources are O6-planes along
`e₁ e₂ e₃` (positive charge) and D6-branes along `e₃ e₄ e₅` (negative charge). Only the projection of the O6-planes is imposed. -/
theorem exists_deSitter_O6_D6 : ∃ D : Config 6, D.IsSolution ∧ D.Λ = 1 ∧ 0 < D.t {0, 1, 2} ∧ D.t {2, 3, 4} < 0 ∧
    (∀ I, I ≠ {0, 1, 2} → I ≠ {2, 3, 4} → D.t I = 0) ∧ (∀ I, D.O I ↔ I = {0, 1, 2}) := by
  obtain ⟨y, -, -, -, -, h⟩ := exists_point
  exact ⟨_, h⟩

end QGdSs6
#print axioms QGdSs6.exists_raw
#print axioms QGdSs6.exists_deSitter_O6_D6
