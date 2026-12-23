import QGdSToDiff

/-! # `dH = 0` and the Bianchi identities with exactly the two sources -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx
set_option maxHeartbeats 1000000

variable (p : Pt)

theorem dH0123 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 1, 2, 3] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0124 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 1, 2, 4] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0125 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 1, 2, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0134 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 1, 3, 4] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0135 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 1, 3, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0145 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 1, 4, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0234 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 2, 3, 4] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0235 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 2, 3, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0245 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 2, 4, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH0345 (h : p.Eqs) : dext p.f (frm p.cH 3) ![0, 3, 4, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH1234 (h : p.Eqs) : dext p.f (frm p.cH 3) ![1, 2, 3, 4] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH1235 (h : p.Eqs) : dext p.f (frm p.cH 3) ![1, 2, 3, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH1245 (h : p.Eqs) : dext p.f (frm p.cH 3) ![1, 2, 4, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH1345 (h : p.Eqs) : dext p.f (frm p.cH 3) ![1, 3, 4, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dH2345 (h : p.Eqs) : dext p.f (frm p.cH 3) ![2, 3, 4, 5] = 0 := by
  rw [d_three p (frm_alt _ _)]
  simp only [Pt.sf, frm_three]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]
  linarith [h.dH]

theorem dH_eq (h : p.Eqs) (v : Fin 4 → Fin 6) : dext p.cfg.f p.cfg.H v = 0 := by
  refine ext_list W4 al4 (B := fun _ => 0) (dext_alt p.f (frm p.cH 3)) (fun _ _ => by simp) (fun i => ?_) v
  fin_cases i
  · exact dH0123 p h
  · exact dH0124 p h
  · exact dH0125 p h
  · exact dH0134 p h
  · exact dH0135 p h
  · exact dH0145 p h
  · exact dH0234 p h
  · exact dH0235 p h
  · exact dH0245 p h
  · exact dH0345 p h
  · exact dH1234 p h
  · exact dH1235 p h
  · exact dH1245 p h
  · exact dH1345 p h
  · exact dH2345 p h

theorem dF012 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 1, 2] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF013 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 1, 3] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF014 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 1, 4] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF015 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 1, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF023 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 2, 3] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF024 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 2, 4] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF025 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 2, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF034 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 3, 4] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF035 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 3, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF045 (h : p.Eqs) : dext p.f (frm p.cF 2) ![0, 4, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF123 (h : p.Eqs) : dext p.f (frm p.cF 2) ![1, 2, 3] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF124 (h : p.Eqs) : dext p.f (frm p.cF 2) ![1, 2, 4] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF125 (h : p.Eqs) : dext p.f (frm p.cF 2) ![1, 2, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF134 (h : p.Eqs) : dext p.f (frm p.cF 2) ![1, 3, 4] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF135 (h : p.Eqs) : dext p.f (frm p.cF 2) ![1, 3, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF145 (h : p.Eqs) : dext p.f (frm p.cF 2) ![1, 4, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF234 (h : p.Eqs) : dext p.f (frm p.cF 2) ![2, 3, 4] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF235 (h : p.Eqs) : dext p.f (frm p.cF 2) ![2, 3, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF245 (h : p.Eqs) : dext p.f (frm p.cF 2) ![2, 4, 5] = 0 := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dF345 (h : p.Eqs) : dext p.f (frm p.cF 2) ![3, 4, 5] = p.t₆ := by
  rw [d_two p]
  simp only [Pt.sf, frm_two]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]
  linarith [h.bi2]

theorem bi2_eq (h : p.Eqs) (v : Fin 3 → Fin 6) :
    dext p.cfg.f (p.cfg.F 2) v - wedge p.cfg.H (p.cfg.F 0) v = p.cfg.src 3 v := by
  rw [F_zero p (q := 0) (by decide) (by decide), wedge_zero]
  refine (sub_zero _).trans ?_
  refine ext_list W3 al3 (dext_alt p.f (frm p.cF 2)) (src_alt p 3) (fun i => ?_) v
  rw [src3]
  fin_cases i
  · exact (dF012 p h).trans (if_neg (by decide)).symm
  · exact (dF013 p h).trans (if_neg (by decide)).symm
  · exact (dF014 p h).trans (if_neg (by decide)).symm
  · exact (dF015 p h).trans (if_neg (by decide)).symm
  · exact (dF023 p h).trans (if_neg (by decide)).symm
  · exact (dF024 p h).trans (if_neg (by decide)).symm
  · exact (dF025 p h).trans (if_neg (by decide)).symm
  · exact (dF034 p h).trans (if_neg (by decide)).symm
  · exact (dF035 p h).trans (if_neg (by decide)).symm
  · exact (dF045 p h).trans (if_neg (by decide)).symm
  · exact (dF123 p h).trans (if_neg (by decide)).symm
  · exact (dF124 p h).trans (if_neg (by decide)).symm
  · exact (dF125 p h).trans (if_neg (by decide)).symm
  · exact (dF134 p h).trans (if_neg (by decide)).symm
  · exact (dF135 p h).trans (if_neg (by decide)).symm
  · exact (dF145 p h).trans (if_neg (by decide)).symm
  · exact (dF234 p h).trans (if_neg (by decide)).symm
  · exact (dF235 p h).trans (if_neg (by decide)).symm
  · exact (dF245 p h).trans (if_neg (by decide)).symm
  · exact (dF345 p h).trans (if_pos rfl).symm

end QGdSTo
#print axioms QGdSTo.dH_eq
#print axioms QGdSTo.bi2_eq
