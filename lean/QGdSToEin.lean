import QGdSToBiA
import QGdSToBiB
import QGdSToEinA

/-! # The configuration solves all equations -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx
set_option maxHeartbeats 1000000

variable (p : Pt)

theorem ein_eq (h : p.Eqs) (x y : Fin 6) : ric p.cfg.f x y = 1 / 2 * cip p.cfg.H p.cfg.H x y
    + 1 / 2 * ∑ m ∈ range 6, cip (p.cfg.F (m + 1)) (p.cfg.F (m + 1)) x y
    + if x = y then 1 / 2 * ∑ I, (if x ∈ I then p.cfg.t I else 0)
      - 1 / 4 * (∑ I, p.cfg.t I + p.cfg.F2) else 0 := by
  have T : ∑ I, p.cfg.t I = p.t₄ + p.t₆ := by
    have := sum_t p (fun _ => 1)
    simpa only [mul_one] using this
  have F2 : p.cfg.F2 = nsq (p.cfg.F 2) + nsq (p.cfg.F 4) := by
    show ∑ q ∈ range 7, nsq (p.cfg.F q) = _
    have z : ∀ q, q ≠ 2 → q ≠ 4 → nsq (p.cfg.F q) = 0 := fun q h1 h3 => by rw [F_zero p h1 h3, nsq_zero]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, range_zero, sum_empty, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
      z 3 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide)]
    ring
  have s1 : ∑ I, (if x ∈ I then p.cfg.t I else 0) = ![p.t₆, p.t₆, p.t₆, p.t₄, 0, 0] x := by
    have : ∑ I, (if x ∈ I then p.cfg.t I else 0)
        = p.t₄ * (if x ∈ I₄ then 1 else 0) + p.t₆ * (if x ∈ I₆ then 1 else 0) := by
      rw [← sum_t p (fun I => if x ∈ I then 1 else 0)]
      exact sum_congr rfl fun I _ => by split_ifs <;> simp
    rw [this]
    fin_cases x <;> simp [I₄, I₆]
  have s2 : ∑ m ∈ range 6, cip (p.cfg.F (m + 1)) (p.cfg.F (m + 1)) x y = p.qF x y + p.qG x y := by
    have z : ∀ m, m ≠ 1 → m ≠ 3 → cip (p.cfg.F (m + 1)) (p.cfg.F (m + 1)) x y = 0 := fun m h1 h3 => by
      rw [F_zero p (q := m + 1) (by omega) (by omega), cip_zero]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      range_zero, sum_empty, z 0 (by decide) (by decide), z 2 (by decide) (by decide),
      z 4 (by decide) (by decide), z 5 (by decide) (by decide), ← cipF, ← cipG]
    ring
  rw [T, F2, nsq_F, nsq_G, s1, s2, cipH]
  refine (ricR p x y).trans ?_
  have sy : ∀ x y, p.qR x y = p.qR y x ∧ p.qH x y = p.qH y x ∧ p.qF x y = p.qF y x ∧ p.qG x y = p.qG y x := by
    intro x y; unfold Pt.qR Pt.qH Pt.qF Pt.qG
    refine ⟨by ring, by ring, by ring, by ring⟩
  have off : ∀ x y : Fin 6, x < y → p.qR x y = 1 / 2 * p.qH x y + 1 / 2 * (p.qF x y + p.qG x y) := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (by decide)
    · exact E01 p h
    · exact E02 p h
    · exact E03 p h
    · exact E04 p h
    · exact E05 p h
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact E12 p h
    · exact E13 p h
    · exact E14 p h
    · exact E15 p h
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact E23 p h
    · exact E24 p h
    · exact E25 p h
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact E34 p h
    · exact E35 p h
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact E45 p h
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [if_neg hxy.ne, add_zero]; exact off x y hxy
  · subst hxy
    rw [if_pos rfl]
    have dg : p.qR x x = 1 / 2 * p.qH x x + 1 / 2 * (p.qF x x + p.qG x x) + p.qD x := by
      fin_cases x
      · exact E00 p h
      · exact E11 p h
      · exact E22 p h
      · exact E33 p h
      · exact E44 p h
      · exact E55 p h
    rw [dg]; unfold Pt.qD; ring
  · rw [if_neg hxy.ne', add_zero, (sy x y).1, (sy x y).2.1, (sy x y).2.2.1, (sy x y).2.2.2]; exact off y x hxy

/-- The configuration solves every equation of `Config.IsSolution`. -/
theorem isSolution (h : p.Eqs) (h6 : p.t₆ ≤ 0) : p.cfg.IsSolution where
  anti := f_anti p
  jac := f_jac p
  unim := f_unim p
  altH := frm_alt p.cH 3
  altF := F_alt p
  type := Or.inl fun q hq => F_zero p (by rintro rfl; exact absurd hq (by decide)) (by rintro rfl; exact absurd hq (by decide))
  sign := fun _ => one_pow 2
  t9 := by
    show (if (univ : Finset (Fin 6)) = I₄ then p.t₄ else 0) + (if (univ : Finset (Fin 6)) = I₆ then p.t₆ else 0) = 0
    rw [if_neg (by decide), if_neg (by decide)]; ring
  dbrane := fun I hI => by
    have h4 : ¬ I = I₄ := hI
    show (if I = I₄ then p.t₄ else 0) + (if I = I₆ then p.t₆ else 0) ≤ 0
    rw [if_neg h4, zero_add]; split_ifs
    · exact h6
    · exact le_rfl
  projf := projf p
  projH := projH p
  projF := projF p
  L1 := by
    have T : ∑ I, p.cfg.t I = p.t₄ + p.t₆ := by
      have := sum_t p (fun _ => 1)
      simpa only [mul_one] using this
    have z : ∀ q, q ≠ 2 → q ≠ 4 → nsq (p.cfg.F q) = 0 := fun q h1 h3 => by rw [F_zero p h1 h3, nsq_zero]
    rw [T]; unfold Config.F2
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, range_zero, sum_empty, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
      z 3 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide), nsq_F, nsq_G]
    show 4 * (1 : ℝ) = _
    linear_combination h.L1
  L2 := by
    have e : ∑ I, (6 - ((Iᶜ).card : ℝ)) * p.cfg.t I = p.t₄ + 3 * p.t₆ := by
      rw [sum_congr rfl fun I _ => mul_comm (6 - ((Iᶜ).card : ℝ)) (p.cfg.t I), sum_t p,
        show (I₄ᶜ).card = 5 by decide, show (I₆ᶜ).card = 3 by decide]
      push_cast; ring
    have z : ∀ q, q ≠ 2 → q ≠ 4 → nsq (p.cfg.F q) = 0 := fun q h1 h3 => by rw [F_zero p h1 h3, nsq_zero]
    rw [e, nsq_H, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, range_zero, sum_empty, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
      z 3 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide), nsq_F, nsq_G]
    push_cast; linear_combination (-1 : ℝ) * h.L2
  ein := ein_eq p h
  bi0 := fun v => by
    rw [src_eq, pv_deg (I := I₄) (k := 1) (by decide), pv_deg (I := I₆) (k := 1) (by decide)]; simp
  bi1 := fun v => by
    rw [src_eq, pv_deg (I := I₄) (k := 2) (by decide), pv_deg (I := I₆) (k := 2) (by decide),
      F_zero p (q := 1) (by decide) (by decide), dext_zero]; simp
  bi2 := bi2_eq p h
  bi3 := fun v => by
    rw [src_eq, pv_deg (I := I₄) (k := 4) (by decide), pv_deg (I := I₆) (k := 4) (by decide),
      F_zero p (q := 3) (by decide) (by decide), F_zero p (q := 1) (by decide) (by decide), dext_zero, wedge_zero]; simp
  bi4 := bi4_eq p h
  bi5 := fun v => by
    rw [src_eq, pv_deg (I := I₄) (k := 6) (by decide), pv_deg (I := I₆) (k := 6) (by decide),
      F_zero p (q := 5) (by decide) (by decide), F_zero p (q := 3) (by decide) (by decide), dext_zero, wedge_zero]; simp
  dH := dH_eq p h
  fluxB := fluxB_eq p h
  fluxC0 := fluxC0_eq p
  fluxC := fluxC_eq p h

end QGdSTo
#print axioms QGdSTo.isSolution
