import QGdSToFlux

/-! # The components of the Einstein equation -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx
set_option maxHeartbeats 1000000

variable (p : Pt)

/-- `⟨ι_x H, ι_y H⟩` -/
def Pt.qH (p : Pt) (x y : Fin 6) : ℝ := e3 p.cH x 0 1 * e3 p.cH y 0 1 + e3 p.cH x 0 2 * e3 p.cH y 0 2 + e3 p.cH x 0 3 * e3 p.cH y 0 3 + e3 p.cH x 0 4 * e3 p.cH y 0 4 + e3 p.cH x 0 5 * e3 p.cH y 0 5 + e3 p.cH x 1 2 * e3 p.cH y 1 2 + e3 p.cH x 1 3 * e3 p.cH y 1 3 + e3 p.cH x 1 4 * e3 p.cH y 1 4 + e3 p.cH x 1 5 * e3 p.cH y 1 5 + e3 p.cH x 2 3 * e3 p.cH y 2 3 + e3 p.cH x 2 4 * e3 p.cH y 2 4 + e3 p.cH x 2 5 * e3 p.cH y 2 5 + e3 p.cH x 3 4 * e3 p.cH y 3 4 + e3 p.cH x 3 5 * e3 p.cH y 3 5 + e3 p.cH x 4 5 * e3 p.cH y 4 5
/-- `⟨ι_x F₂, ι_y F₂⟩` -/
def Pt.qF (p : Pt) (x y : Fin 6) : ℝ := e2 p.cF x 0 * e2 p.cF y 0 + e2 p.cF x 1 * e2 p.cF y 1 + e2 p.cF x 2 * e2 p.cF y 2 + e2 p.cF x 3 * e2 p.cF y 3 + e2 p.cF x 4 * e2 p.cF y 4 + e2 p.cF x 5 * e2 p.cF y 5
/-- `⟨ι_x F₄, ι_y F₄⟩` -/
def Pt.qG (p : Pt) (x y : Fin 6) : ℝ := e4 p.cG x 0 1 2 * e4 p.cG y 0 1 2 + e4 p.cG x 0 1 3 * e4 p.cG y 0 1 3 + e4 p.cG x 0 1 4 * e4 p.cG y 0 1 4 + e4 p.cG x 0 1 5 * e4 p.cG y 0 1 5 + e4 p.cG x 0 2 3 * e4 p.cG y 0 2 3 + e4 p.cG x 0 2 4 * e4 p.cG y 0 2 4 + e4 p.cG x 0 2 5 * e4 p.cG y 0 2 5 + e4 p.cG x 0 3 4 * e4 p.cG y 0 3 4 + e4 p.cG x 0 3 5 * e4 p.cG y 0 3 5 + e4 p.cG x 0 4 5 * e4 p.cG y 0 4 5 + e4 p.cG x 1 2 3 * e4 p.cG y 1 2 3 + e4 p.cG x 1 2 4 * e4 p.cG y 1 2 4 + e4 p.cG x 1 2 5 * e4 p.cG y 1 2 5 + e4 p.cG x 1 3 4 * e4 p.cG y 1 3 4 + e4 p.cG x 1 3 5 * e4 p.cG y 1 3 5 + e4 p.cG x 1 4 5 * e4 p.cG y 1 4 5 + e4 p.cG x 2 3 4 * e4 p.cG y 2 3 4 + e4 p.cG x 2 3 5 * e4 p.cG y 2 3 5 + e4 p.cG x 2 4 5 * e4 p.cG y 2 4 5 + e4 p.cG x 3 4 5 * e4 p.cG y 3 4 5
/-- the Ricci tensor -/
noncomputable def Pt.qR (p : Pt) (x y : Fin 6) : ℝ := 1 / 2 * (p.N x 0 * p.N y 0 + p.N x 1 * p.N y 1 + p.N x 2 * p.N y 2 + p.N x 3 * p.N y 3 + p.N x 4 * p.N y 4 + p.N x 5 * p.N y 5)
  - 1 / 2 * (p.N 0 x * p.N 0 y + p.N 1 x * p.N 1 y + p.N 2 x * p.N 2 y + p.N 3 x * p.N 3 y + p.N 4 x * p.N 4 y + p.N 5 x * p.N 5 y)
  - 1 / 2 * (2 * (p.a₁ * p.n₁) + (p.a₁ ^ 2 + p.a₂ ^ 2 + p.a₃ ^ 2 + p.n₁ ^ 2 + p.n₂ ^ 2)) * (dd x * dd y)
/-- the trace terms -/
noncomputable def Pt.qD (p : Pt) (x : Fin 6) : ℝ := 1 / 2 * (![p.t₆, p.t₆, p.t₆, p.t₄, 0, 0] x) - 1 / 4 * (p.t₄ + p.t₆
  + (p.p₁ ^ 2 + p.p₂ ^ 2 + p.p₃ ^ 2 + p.p₄ ^ 2 + p.p₅ ^ 2 + p.p₆ ^ 2 + p.g₁ ^ 2 + p.g₂ ^ 2 + p.g₃ ^ 2 + p.g₄ ^ 2))

theorem cipH (x y : Fin 6) : cip p.cfg.H p.cfg.H x y = p.qH x y := by
  refine (show _ = ip (fun w : Fin 2 → Fin 6 => frm p.cH 3 (Fin.cons x w : Fin 3 → Fin 6))
    (fun w : Fin 2 → Fin 6 => frm p.cH 3 (Fin.cons y w : Fin 3 → Fin 6)) from rfl).trans ?_
  refine (ip2s ((frm_alt p.cH 3).contract x) ((frm_alt p.cH 3).contract y)).trans ?_
  rw [sum15]
  unfold Pt.qH
  simp only [← frm_three]; rfl
theorem cipF (x y : Fin 6) : cip (p.cfg.F 2) (p.cfg.F 2) x y = p.qF x y := by
  refine (cip2 (frm p.cF 2) x y).trans ?_
  rw [Fin.sum_univ_six]; simp only [frm_two]; rfl
theorem cipG (x y : Fin 6) : cip (p.cfg.F 4) (p.cfg.F 4) x y = p.qG x y := by
  refine (show _ = ip (fun w : Fin 3 → Fin 6 => frm p.cG 4 (Fin.cons x w : Fin 4 → Fin 6))
    (fun w : Fin 3 → Fin 6 => frm p.cG 4 (Fin.cons y w : Fin 4 → Fin 6)) from rfl).trans ?_
  refine (ip3s ((frm_alt p.cG 4).contract x) ((frm_alt p.cG 4).contract y)).trans ?_
  rw [sum20]
  unfold Pt.qG
  simp only [← frm_four]; rfl

theorem ricR (x y : Fin 6) : ric p.f x y = p.qR x y := by
  have e : ∑ a, ∑ c, (p.N a c * p.N c a + p.N a c * p.N a c)
      = 2 * (p.a₁ * p.n₁) + (p.a₁ ^ 2 + p.a₂ ^ 2 + p.a₃ ^ 2 + p.n₁ ^ 2 + p.n₂ ^ 2) := by
    simp only [Fin.sum_univ_six]
    simp [Pt.N]; ring
  rw [ric_eq, e, Fin.sum_univ_six, Fin.sum_univ_six]; rfl

theorem E00 (h : p.Eqs) : p.qR 0 0 = 1 / 2 * p.qH 0 0 + 1 / 2 * (p.qF 0 0 + p.qG 0 0) + p.qD 0 := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e00]

theorem E01 (h : p.Eqs) : p.qR 0 1 = 1 / 2 * p.qH 0 1 + 1 / 2 * (p.qF 0 1 + p.qG 0 1) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e01]

theorem E02 (h : p.Eqs) : p.qR 0 2 = 1 / 2 * p.qH 0 2 + 1 / 2 * (p.qF 0 2 + p.qG 0 2) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e02]

theorem E03 (h : p.Eqs) : p.qR 0 3 = 1 / 2 * p.qH 0 3 + 1 / 2 * (p.qF 0 3 + p.qG 0 3) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E04 (h : p.Eqs) : p.qR 0 4 = 1 / 2 * p.qH 0 4 + 1 / 2 * (p.qF 0 4 + p.qG 0 4) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E05 (h : p.Eqs) : p.qR 0 5 = 1 / 2 * p.qH 0 5 + 1 / 2 * (p.qF 0 5 + p.qG 0 5) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e05]

theorem E11 (h : p.Eqs) : p.qR 1 1 = 1 / 2 * p.qH 1 1 + 1 / 2 * (p.qF 1 1 + p.qG 1 1) + p.qD 1 := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e11]

theorem E12 (h : p.Eqs) : p.qR 1 2 = 1 / 2 * p.qH 1 2 + 1 / 2 * (p.qF 1 2 + p.qG 1 2) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e12]

theorem E13 (h : p.Eqs) : p.qR 1 3 = 1 / 2 * p.qH 1 3 + 1 / 2 * (p.qF 1 3 + p.qG 1 3) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E14 (h : p.Eqs) : p.qR 1 4 = 1 / 2 * p.qH 1 4 + 1 / 2 * (p.qF 1 4 + p.qG 1 4) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E15 (h : p.Eqs) : p.qR 1 5 = 1 / 2 * p.qH 1 5 + 1 / 2 * (p.qF 1 5 + p.qG 1 5) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E22 (h : p.Eqs) : p.qR 2 2 = 1 / 2 * p.qH 2 2 + 1 / 2 * (p.qF 2 2 + p.qG 2 2) + p.qD 2 := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e22]

theorem E23 (h : p.Eqs) : p.qR 2 3 = 1 / 2 * p.qH 2 3 + 1 / 2 * (p.qF 2 3 + p.qG 2 3) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E24 (h : p.Eqs) : p.qR 2 4 = 1 / 2 * p.qH 2 4 + 1 / 2 * (p.qF 2 4 + p.qG 2 4) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e24]

theorem E25 (h : p.Eqs) : p.qR 2 5 = 1 / 2 * p.qH 2 5 + 1 / 2 * (p.qF 2 5 + p.qG 2 5) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e25]

theorem E33 (h : p.Eqs) : p.qR 3 3 = 1 / 2 * p.qH 3 3 + 1 / 2 * (p.qF 3 3 + p.qG 3 3) + p.qD 3 := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e33]

theorem E34 (h : p.Eqs) : p.qR 3 4 = 1 / 2 * p.qH 3 4 + 1 / 2 * (p.qF 3 4 + p.qG 3 4) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E35 (h : p.Eqs) : p.qR 3 5 = 1 / 2 * p.qH 3 5 + 1 / 2 * (p.qF 3 5 + p.qG 3 5) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]

theorem E44 (h : p.Eqs) : p.qR 4 4 = 1 / 2 * p.qH 4 4 + 1 / 2 * (p.qF 4 4 + p.qG 4 4) + p.qD 4 := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e44]

theorem E45 (h : p.Eqs) : p.qR 4 5 = 1 / 2 * p.qH 4 5 + 1 / 2 * (p.qF 4 5 + p.qG 4 5) := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e45]

theorem E55 (h : p.Eqs) : p.qR 5 5 = 1 / 2 * p.qH 5 5 + 1 / 2 * (p.qF 5 5 + p.qG 5 5) + p.qD 5 := by
  simp only [Pt.qR, Pt.qH, Pt.qF, Pt.qG, Pt.qD]
  simp [e2, e3, e4, s2, sz, Pt.cH, Pt.cF, Pt.cG, Pt.N, dd]
  linarith [h.e55]

end QGdSTo
#print axioms QGdSTo.E44
