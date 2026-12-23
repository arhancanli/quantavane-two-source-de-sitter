import QGdSToDiff

/-! # The equations of motion of the fluxes; norms -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx
set_option maxHeartbeats 1000000

variable (p : Pt)

theorem sum15 (g : Fin 15 → ℝ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
theorem sum20 (g : Fin 20 → ℝ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 + g 19 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

/-- pairing with `ipH` -/
theorem ipH {X : Ten 6 3} (hX : Alt X) : ip X (frm p.cH 3) = p.h₁ * X ![0, 1, 4] + p.h₂ * X ![0, 2, 4] + p.h₃ * X ![0, 2, 5] + p.h₄ * X ![1, 2, 5] + p.h₅ * X ![1, 4, 5] := by
  rw [ip3s hX (frm_alt _ _), sum20]
  refine (show _ = X ![0, 1, 2] * e3 (n := 6) p.cH 0 1 2 + X ![0, 1, 3] * e3 (n := 6) p.cH 0 1 3 + X ![0, 1, 4] * e3 (n := 6) p.cH 0 1 4 + X ![0, 1, 5] * e3 (n := 6) p.cH 0 1 5 + X ![0, 2, 3] * e3 (n := 6) p.cH 0 2 3 + X ![0, 2, 4] * e3 (n := 6) p.cH 0 2 4 + X ![0, 2, 5] * e3 (n := 6) p.cH 0 2 5 + X ![0, 3, 4] * e3 (n := 6) p.cH 0 3 4 + X ![0, 3, 5] * e3 (n := 6) p.cH 0 3 5 + X ![0, 4, 5] * e3 (n := 6) p.cH 0 4 5 + X ![1, 2, 3] * e3 (n := 6) p.cH 1 2 3 + X ![1, 2, 4] * e3 (n := 6) p.cH 1 2 4 + X ![1, 2, 5] * e3 (n := 6) p.cH 1 2 5 + X ![1, 3, 4] * e3 (n := 6) p.cH 1 3 4 + X ![1, 3, 5] * e3 (n := 6) p.cH 1 3 5 + X ![1, 4, 5] * e3 (n := 6) p.cH 1 4 5 + X ![2, 3, 4] * e3 (n := 6) p.cH 2 3 4 + X ![2, 3, 5] * e3 (n := 6) p.cH 2 3 5 + X ![2, 4, 5] * e3 (n := 6) p.cH 2 4 5 + X ![3, 4, 5] * e3 (n := 6) p.cH 3 4 5 from ?_).trans ?_
  · simp only [← frm_three]; rfl
  · simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]; try ring

/-- pairing with `ipF` -/
theorem ipF {X : Ten 6 2} (hX : Alt X) : ip X (frm p.cF 2) = p.p₁ * X ![0, 4] + p.p₂ * X ![0, 5] + p.p₃ * X ![1, 4] + p.p₄ * X ![1, 5] + p.p₅ * X ![2, 4] + p.p₆ * X ![2, 5] := by
  rw [ip2s hX (frm_alt _ _), sum15]
  refine (show _ = X ![0, 1] * e2 (n := 6) p.cF 0 1 + X ![0, 2] * e2 (n := 6) p.cF 0 2 + X ![0, 3] * e2 (n := 6) p.cF 0 3 + X ![0, 4] * e2 (n := 6) p.cF 0 4 + X ![0, 5] * e2 (n := 6) p.cF 0 5 + X ![1, 2] * e2 (n := 6) p.cF 1 2 + X ![1, 3] * e2 (n := 6) p.cF 1 3 + X ![1, 4] * e2 (n := 6) p.cF 1 4 + X ![1, 5] * e2 (n := 6) p.cF 1 5 + X ![2, 3] * e2 (n := 6) p.cF 2 3 + X ![2, 4] * e2 (n := 6) p.cF 2 4 + X ![2, 5] * e2 (n := 6) p.cF 2 5 + X ![3, 4] * e2 (n := 6) p.cF 3 4 + X ![3, 5] * e2 (n := 6) p.cF 3 5 + X ![4, 5] * e2 (n := 6) p.cF 4 5 from ?_).trans ?_
  · simp only [← frm_two]; rfl
  · simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]; try ring

/-- pairing with `ipG` -/
theorem ipG {X : Ten 6 4} (hX : Alt X) : ip X (frm p.cG 4) = p.g₁ * X ![0, 1, 2, 3] + p.g₂ * X ![0, 1, 3, 4] + p.g₃ * X ![0, 1, 3, 5] + p.g₄ * X ![1, 2, 3, 5] := by
  rw [ip4s hX (frm_alt _ _), sum15]
  refine (show _ = X ![0, 1, 2, 3] * e4 (n := 6) p.cG 0 1 2 3 + X ![0, 1, 2, 4] * e4 (n := 6) p.cG 0 1 2 4 + X ![0, 1, 2, 5] * e4 (n := 6) p.cG 0 1 2 5 + X ![0, 1, 3, 4] * e4 (n := 6) p.cG 0 1 3 4 + X ![0, 1, 3, 5] * e4 (n := 6) p.cG 0 1 3 5 + X ![0, 1, 4, 5] * e4 (n := 6) p.cG 0 1 4 5 + X ![0, 2, 3, 4] * e4 (n := 6) p.cG 0 2 3 4 + X ![0, 2, 3, 5] * e4 (n := 6) p.cG 0 2 3 5 + X ![0, 2, 4, 5] * e4 (n := 6) p.cG 0 2 4 5 + X ![0, 3, 4, 5] * e4 (n := 6) p.cG 0 3 4 5 + X ![1, 2, 3, 4] * e4 (n := 6) p.cG 1 2 3 4 + X ![1, 2, 3, 5] * e4 (n := 6) p.cG 1 2 3 5 + X ![1, 2, 4, 5] * e4 (n := 6) p.cG 1 2 4 5 + X ![1, 3, 4, 5] * e4 (n := 6) p.cG 1 3 4 5 + X ![2, 3, 4, 5] * e4 (n := 6) p.cG 2 3 4 5 from ?_).trans ?_
  · simp only [← frm_four]; rfl
  · simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]; try ring

theorem fluxB_eq (h : p.Eqs) (B : Ten 6 2) (hB : Alt B) : ip (dext p.cfg.f B) p.cfg.H
    + ∑ q ∈ range 5, ip (wedge B (p.cfg.F q)) (p.cfg.F (2 + q)) = 0 := by
  have s : ∑ q ∈ range 5, ip (wedge B (p.cfg.F q)) (p.cfg.F (2 + q)) = ip (wedge B (p.cfg.F 2)) (p.cfg.F (2 + 2)) := by
    refine sum_eq_single 2 (fun q _ hq => ?_) (by simp)
    by_cases h4 : q = 4
    · subst h4
      rw [F_zero p (q := 2 + 4) (by decide) (by decide), ip_zero_right]
    · rw [F_zero p hq h4, wedge_zero, ip_zero_left]
  rw [s]
  refine (congrArg₂ (fun r s : ℝ => r + s) (ipH p (dext_alt p.f B)) (ipG p (wedge_alt B (frm p.cF 2)))).trans ?_
  have b00 : B ![0, 0] = 0 := hB.eq_zero (i := 0) (j := 1) (by decide) rfl
  have b10 : B ![1, 0] = -B ![0, 1] := hB.two 1 0
  have b11 : B ![1, 1] = 0 := hB.eq_zero (i := 0) (j := 1) (by decide) rfl
  have b30 : B ![3, 0] = -B ![0, 3] := hB.two 3 0
  have b31 : B ![3, 1] = -B ![1, 3] := hB.two 3 1
  have b32 : B ![3, 2] = -B ![2, 3] := hB.two 3 2
  have b33 : B ![3, 3] = 0 := hB.eq_zero (i := 0) (j := 1) (by decide) rfl
  rw [d_two p B 0 1 4, d_two p B 0 2 4, d_two p B 0 2 5, d_two p B 1 2 5, d_two p B 1 4 5]
  refine (congrArg (fun r : ℝ => _ + r) (show _ = p.g₁ * wedge B (frm p.cF 2) ![0, 1, 2, 3] + p.g₂ * wedge B (frm p.cF 2) ![0, 1, 3, 4] + p.g₃ * wedge B (frm p.cF 2) ![0, 1, 3, 5] + p.g₄ * wedge B (frm p.cF 2) ![1, 2, 3, 5] from rfl)).trans ?_
  rw [wedge_two_two (n := 6) hB (frm_alt p.cF 2) 0 1 2 3, wedge_two_two (n := 6) hB (frm_alt p.cF 2) 0 1 3 4, wedge_two_two (n := 6) hB (frm_alt p.cF 2) 0 1 3 5, wedge_two_two (n := 6) hB (frm_alt p.cF 2) 1 2 3 5]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG, b00, b10, b11, b30, b31, b32, b33]
  have k0 := congrArg (fun r : ℝ => B ![0, 3] * r) h.B03
  have k1 := congrArg (fun r : ℝ => B ![1, 3] * r) h.B13
  have k2 := congrArg (fun r : ℝ => B ![2, 3] * r) h.B23
  simp only [mul_zero] at k0 k1 k2
  linarith

theorem fluxC0_eq : ip p.cfg.H (p.cfg.F 3) = 0 := by
  rw [F_zero p (by decide) (by decide), ip_zero_right]

theorem fluxC1 (h : p.Eqs) (C : Ten 6 1) : ip (dext p.f C) (frm p.cF 2) - ip (wedge (frm p.cH 3) C) (frm p.cG 4) = 0 := by
  rw [ipF p (dext_alt p.f C)]
  refine (congrArg (fun r : ℝ => _ - r) (ipG p (wedge_alt (frm p.cH 3) C))).trans ?_
  rw [d_one p C 0 4, d_one p C 0 5, d_one p C 1 4, d_one p C 1 5, d_one p C 2 4, d_one p C 2 5]
  refine (congrArg (fun r : ℝ => _ - r) (show _ = p.g₁ * wedge (frm p.cH 3) C ![0, 1, 2, 3] + p.g₂ * wedge (frm p.cH 3) C ![0, 1, 3, 4] + p.g₃ * wedge (frm p.cH 3) C ![0, 1, 3, 5] + p.g₄ * wedge (frm p.cH 3) C ![1, 2, 3, 5] from rfl)).trans ?_
  rw [wedge_three_one (n := 6) (frm_alt p.cH 3) C 0 1 2 3, wedge_three_one (n := 6) (frm_alt p.cH 3) C 0 1 3 4, wedge_three_one (n := 6) (frm_alt p.cH 3) C 0 1 3 5, wedge_three_one (n := 6) (frm_alt p.cH 3) C 1 2 3 5]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]
  have k0 := congrArg (fun r : ℝ => C ![3] * r) h.C3
  simp only [mul_zero] at k0
  linarith

theorem fluxC3 (C : Ten 6 3) (hC : Alt C) : ip (dext p.f C) (frm p.cG 4) = 0 := by
  refine (ipG p (dext_alt p.f C)).trans ?_
  refine (show _ = p.g₁ * dext p.f C ![0, 1, 2, 3] + p.g₂ * dext p.f C ![0, 1, 3, 4] + p.g₃ * dext p.f C ![0, 1, 3, 5] + p.g₄ * dext p.f C ![1, 2, 3, 5] from rfl).trans ?_
  have c001 : C ![0, 0, 1] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c002 : C ![0, 0, 2] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c003 : C ![0, 0, 3] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c004 : C ![0, 0, 4] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c005 : C ![0, 0, 5] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c101 : C ![1, 0, 1] = 0 := hC.eq_zero (i := 0) (j := 2) (by decide) rfl
  have c102 : C ![1, 0, 2] = -C ![0, 1, 2] := hC.s3a 1 0 2
  have c103 : C ![1, 0, 3] = -C ![0, 1, 3] := hC.s3a 1 0 3
  have c104 : C ![1, 0, 4] = -C ![0, 1, 4] := hC.s3a 1 0 4
  have c105 : C ![1, 0, 5] = -C ![0, 1, 5] := hC.s3a 1 0 5
  have c112 : C ![1, 1, 2] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c113 : C ![1, 1, 3] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c114 : C ![1, 1, 4] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c115 : C ![1, 1, 5] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c301 : C ![3, 0, 1] = C ![0, 1, 3] := by rw [hC.s3a 3 0 1, hC.s3b 0 3 1, neg_neg]
  have c302 : C ![3, 0, 2] = C ![0, 2, 3] := by rw [hC.s3a 3 0 2, hC.s3b 0 3 2, neg_neg]
  have c303 : C ![3, 0, 3] = 0 := hC.eq_zero (i := 0) (j := 2) (by decide) rfl
  have c304 : C ![3, 0, 4] = -C ![0, 3, 4] := hC.s3a 3 0 4
  have c305 : C ![3, 0, 5] = -C ![0, 3, 5] := hC.s3a 3 0 5
  have c312 : C ![3, 1, 2] = C ![1, 2, 3] := by rw [hC.s3a 3 1 2, hC.s3b 1 3 2, neg_neg]
  have c313 : C ![3, 1, 3] = 0 := hC.eq_zero (i := 0) (j := 2) (by decide) rfl
  have c314 : C ![3, 1, 4] = -C ![1, 3, 4] := hC.s3a 3 1 4
  have c315 : C ![3, 1, 5] = -C ![1, 3, 5] := hC.s3a 3 1 5
  have c323 : C ![3, 2, 3] = 0 := hC.eq_zero (i := 0) (j := 2) (by decide) rfl
  have c324 : C ![3, 2, 4] = -C ![2, 3, 4] := hC.s3a 3 2 4
  have c325 : C ![3, 2, 5] = -C ![2, 3, 5] := hC.s3a 3 2 5
  have c334 : C ![3, 3, 4] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  have c335 : C ![3, 3, 5] = 0 := hC.eq_zero (i := 0) (j := 1) (by decide) rfl
  rw [d_three p hC 0 1 2 3, d_three p hC 0 1 3 4, d_three p hC 0 1 3 5, d_three p hC 1 2 3 5]
  simp only [Pt.sf]
  simp [e2, s2, sz, Pt.c3, Pt.c0, Pt.c1, c001, c002, c003, c004, c005, c101, c102, c103, c104, c105, c112, c113, c114, c115, c301, c302, c303, c304, c305, c312, c313, c314, c315, c323, c324, c325, c334, c335]
  first | done | ring | linarith

theorem fluxC_eq (h : p.Eqs) (m : ℕ) (C : Ten 6 (m + 1)) (hC : Alt C) :
    ip (dext p.cfg.f C) (p.cfg.F (2 + m)) - ip (wedge p.cfg.H C) (p.cfg.F (3 + (m + 1))) = 0 := by
  by_cases h0 : m = 0
  · subst h0; exact fluxC1 p h C
  rw [F_zero p (q := 3 + (m + 1)) (by omega) (by omega), ip_zero_right, sub_zero]
  by_cases h2 : m = 2
  · subst h2; exact fluxC3 p C hC
  · rw [F_zero p (q := 2 + m) (by omega) (by omega), ip_zero_right]

theorem nsq_H : nsq p.cfg.H = p.h₁ ^ 2 + p.h₂ ^ 2 + p.h₃ ^ 2 + p.h₄ ^ 2 + p.h₅ ^ 2 := by
  refine (ipH p (frm_alt p.cH 3)).trans ?_
  simp only [frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]; try ring
theorem nsq_F : nsq (p.cfg.F 2) = p.p₁ ^ 2 + p.p₂ ^ 2 + p.p₃ ^ 2 + p.p₄ ^ 2 + p.p₅ ^ 2 + p.p₆ ^ 2 := by
  refine (ipF p (frm_alt p.cF 2)).trans ?_
  simp only [frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]; try ring
theorem nsq_G : nsq (p.cfg.F 4) = p.g₁ ^ 2 + p.g₂ ^ 2 + p.g₃ ^ 2 + p.g₄ ^ 2 := by
  refine (ipG p (frm_alt p.cG 4)).trans ?_
  simp only [frm_four]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]; try ring

end QGdSTo
#print axioms QGdSTo.fluxB_eq
#print axioms QGdSTo.fluxC_eq
#print axioms QGdSTo.nsq_G
