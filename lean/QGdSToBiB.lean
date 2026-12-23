import QGdSToDiff

/-! # The Bianchi identity of `F₄` with the O4-planes as source -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx
set_option maxHeartbeats 1000000

variable (p : Pt)

theorem dG01234 (h : p.Eqs) : dext p.f (frm p.cG 4) ![0, 1, 2, 3, 4]
    - wedge (frm p.cH 3 : Ten 6 3) (frm p.cF 2 : Ten 6 2) ![0, 1, 2, 3, 4] = 0 := by
  rw [d_four p (frm_alt _ _)]
  refine (congrArg (fun r : ℝ => _ - r) (wedge_three_two (n := 6) (frm_alt p.cH 3) (frm_alt p.cF 2) 0 1 2 3 4)).trans ?_
  simp only [Pt.sf, frm_two, frm_three, frm_four]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dG01235 (h : p.Eqs) : dext p.f (frm p.cG 4) ![0, 1, 2, 3, 5]
    - wedge (frm p.cH 3 : Ten 6 3) (frm p.cF 2 : Ten 6 2) ![0, 1, 2, 3, 5] = 0 := by
  rw [d_four p (frm_alt _ _)]
  refine (congrArg (fun r : ℝ => _ - r) (wedge_three_two (n := 6) (frm_alt p.cH 3) (frm_alt p.cF 2) 0 1 2 3 5)).trans ?_
  simp only [Pt.sf, frm_two, frm_three, frm_four]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dG01245 (h : p.Eqs) : dext p.f (frm p.cG 4) ![0, 1, 2, 4, 5]
    - wedge (frm p.cH 3 : Ten 6 3) (frm p.cF 2 : Ten 6 2) ![0, 1, 2, 4, 5] = p.t₄ := by
  rw [d_four p (frm_alt _ _)]
  refine (congrArg (fun r : ℝ => _ - r) (wedge_three_two (n := 6) (frm_alt p.cH 3) (frm_alt p.cF 2) 0 1 2 4 5)).trans ?_
  simp only [Pt.sf, frm_two, frm_three, frm_four]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]
  linarith [h.bi4]

theorem dG01345 (h : p.Eqs) : dext p.f (frm p.cG 4) ![0, 1, 3, 4, 5]
    - wedge (frm p.cH 3 : Ten 6 3) (frm p.cF 2 : Ten 6 2) ![0, 1, 3, 4, 5] = 0 := by
  rw [d_four p (frm_alt _ _)]
  refine (congrArg (fun r : ℝ => _ - r) (wedge_three_two (n := 6) (frm_alt p.cH 3) (frm_alt p.cF 2) 0 1 3 4 5)).trans ?_
  simp only [Pt.sf, frm_two, frm_three, frm_four]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dG02345 (h : p.Eqs) : dext p.f (frm p.cG 4) ![0, 2, 3, 4, 5]
    - wedge (frm p.cH 3 : Ten 6 3) (frm p.cF 2 : Ten 6 2) ![0, 2, 3, 4, 5] = 0 := by
  rw [d_four p (frm_alt _ _)]
  refine (congrArg (fun r : ℝ => _ - r) (wedge_three_two (n := 6) (frm_alt p.cH 3) (frm_alt p.cF 2) 0 2 3 4 5)).trans ?_
  simp only [Pt.sf, frm_two, frm_three, frm_four]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem dG12345 (h : p.Eqs) : dext p.f (frm p.cG 4) ![1, 2, 3, 4, 5]
    - wedge (frm p.cH 3 : Ten 6 3) (frm p.cF 2 : Ten 6 2) ![1, 2, 3, 4, 5] = 0 := by
  rw [d_four p (frm_alt _ _)]
  refine (congrArg (fun r : ℝ => _ - r) (wedge_three_two (n := 6) (frm_alt p.cH 3) (frm_alt p.cF 2) 1 2 3 4 5)).trans ?_
  simp only [Pt.sf, frm_two, frm_three, frm_four]
  simp [e2, e3, e4, s2, sz, Pt.c3, Pt.c0, Pt.c1, Pt.cH, Pt.cF, Pt.cG]

theorem bi4_eq (h : p.Eqs) (v : Fin 5 → Fin 6) :
    dext p.cfg.f (p.cfg.F 4) v - wedge p.cfg.H (p.cfg.F 2) v = p.cfg.src 5 v := by
  have a1 : Alt (fun v : Fin 5 → Fin 6 => dext p.f (frm p.cG 4) v - wedge (frm p.cH 3) (frm p.cF 2) v) := by
    intro v σ
    have e1 := dext_alt p.f (frm p.cG 4) v σ
    have e2 := wedge_alt (frm p.cH 3) (frm p.cF 2) v σ
    show dext p.f (frm p.cG 4) (v ∘ σ) - wedge (frm p.cH 3) (frm p.cF 2) (v ∘ σ) = _
    rw [e1, e2]; ring
  refine ext_list W5 al5 a1 (src_alt p 5) (fun i => ?_) v
  rw [src5]
  fin_cases i
  · exact (dG01234 p h).trans (if_neg (by decide)).symm
  · exact (dG01235 p h).trans (if_neg (by decide)).symm
  · exact (dG01245 p h).trans (if_pos rfl).symm
  · exact (dG01345 p h).trans (if_neg (by decide)).symm
  · exact (dG02345 p h).trans (if_neg (by decide)).symm
  · exact (dG12345 p h).trans (if_neg (by decide)).symm

end QGdSTo
#print axioms QGdSTo.bi4_eq
