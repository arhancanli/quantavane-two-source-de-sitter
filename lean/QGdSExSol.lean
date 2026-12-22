import QGdSExCfg
import Mathlib.Tactic.LinearCombination

/-! # The configuration solves all equations -/

namespace QGdSEx
open Finset QGdS QGdS.Torus

variable (p : Pt)

theorem dH_eq (h : p.Eqs) (v : Fin 4 → Fin 6) : dext p.cfg.f p.cfg.H v = 0 := by
  refine ext_four (B := fun _ => 0) (dext_alt _ _) (fun _ _ => by simp) (fun x y z u hm => ?_) v
  refine (d_three p (H_alt p) x y z u).trans ?_
  have h1 := h.dH
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  simp [Pt.co, br, H_at, v1, v2, dl] <;> linarith

theorem bi3_eq (h : p.Eqs) (v : Fin 4 → Fin 6) : dext p.cfg.f (p.cfg.F 3) v - wedge p.cfg.H (p.cfg.F 1) v = p.cfg.src 4 v := by
  have aF := F_alt p 3
  have a1 : Alt (fun v : Fin 4 → Fin 6 => dext p.f (p.cfg.F 3) v - wedge p.cfg.H (p.cfg.F 1) v) := by
    intro v σ
    show dext p.f (p.cfg.F 3) (v ∘ σ) - wedge p.cfg.H (p.cfg.F 1) (v ∘ σ)
      = sg σ * (dext p.f (p.cfg.F 3) v - wedge p.cfg.H (p.cfg.F 1) v)
    have e1 := dext_alt p.f (p.cfg.F 3) v σ
    have e2 := wedge_alt p.cfg.H (p.cfg.F 1) v σ
    rw [e1, e2]; ring
  have a2 : Alt (fun v : Fin 4 → Fin 6 => p.t₅ * perpVol I₅ 4 v) := by
    intro v σ
    show p.t₅ * perpVol I₅ 4 (v ∘ σ) = sg σ * (p.t₅ * perpVol I₅ 4 v)
    rw [pv_alt I₅ 4]; ring
  rw [src_eq, pv_deg (I := I₇) (k := 4) (by decide)]
  have e0 : p.t₅ * perpVol I₅ 4 v + p.t₇ * (0 : Ten 6 4) v = p.t₅ * perpVol I₅ 4 v := by simp
  refine Eq.trans ?_ e0.symm
  refine ext_four a1 a2 (fun x y z u hm => ?_) v
  refine (congrArg₂ (fun r s : ℝ => r - s) (d_three p aF x y z u)
    (wedge_three_one (H_alt p) (p.cfg.F 1) x y z u)).trans ?_
  rw [F_one, F_three]
  have h1 := h.bi3
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  simp [Pt.co, br, H_at, v1, v2, v3, v4, v5, v50, v55, dl] <;> linarith

theorem bi1_eq (h : p.Eqs) (v : Fin 2 → Fin 6) : dext p.cfg.f (p.cfg.F 1) v = p.cfg.src 2 v := by
  rw [src_eq, pv_deg (I := I₅) (k := 2) (by decide)]
  have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e]
  generalize v 0 = x
  generalize v 1 = y
  refine (dext_one (f_anti p) (p.cfg.F 1) x y).trans ?_
  rw [sumf p x y (fun u => p.cfg.F 1 ![u]), F_one]
  have h1 := h.bi1
  show -(p.co x y * (p.φ * perpVol S₃ 1 ![br x y])) = p.t₅ * (0 : Ten 6 2) ![x, y] + p.t₇ * perpVol I₇ 2 ![x, y]
  rw [v3, v7]
  fin_cases x <;> fin_cases y <;> simp [Pt.co, br, dl] <;> linarith

theorem bi5_eq (v : Fin 6 → Fin 6) : dext p.cfg.f (p.cfg.F 5) v - wedge p.cfg.H (p.cfg.F 3) v = p.cfg.src 6 v := by
  rw [src_eq, pv_deg (I := I₅) (k := 6) (by decide), pv_deg (I := I₇) (k := 6) (by decide),
    F_zero p (by decide) (by decide), dext_zero, F_three]
  have : wedge p.cfg.H (fun v => p.a * perpVol S₄ 3 v + p.c * perpVol S₅ 3 v) v = 0 := by
    refine wedge_eq_zero (p := 3) (q := 3) (fun u hu => ?_) v
    show (p.h₁ * perpVol S₁ 3 (u ∘ Fin.castAdd 3) + p.h₂ * perpVol S₂ 3 (u ∘ Fin.castAdd 3))
      * (p.a * perpVol S₄ 3 (u ∘ Fin.natAdd 3) + p.c * perpVol S₅ 3 (u ∘ Fin.natAdd 3)) = 0
    linear_combination p.h₁ * p.a * pv_wedge_zero (I := S₁) (J := S₄) 0 (by decide) (by decide) u hu
      + p.h₁ * p.c * pv_wedge_zero (I := S₁) (J := S₅) 1 (by decide) (by decide) u hu
      + p.h₂ * p.a * pv_wedge_zero (I := S₂) (J := S₄) 4 (by decide) (by decide) u hu
      + p.h₂ * p.c * pv_wedge_zero (I := S₂) (J := S₅) 2 (by decide) (by decide) u hu
  rw [this]; simp

theorem nsq_H : nsq p.cfg.H = p.h₁ ^ 2 + p.h₂ ^ 2 := nsq_two (by decide) (by decide) (by decide) _ _

theorem nsq_F1 : nsq (p.cfg.F 1) = p.φ ^ 2 := by
  rw [F_one, nsq_smul, nsq_pv (by decide), mul_one]

theorem nsq_F3 : nsq (p.cfg.F 3) = p.a ^ 2 + p.c ^ 2 := by
  rw [F_three]; exact nsq_two (by decide) (by decide) (by decide) _ _

theorem sum_F (g : ℕ → ℝ) : ∑ q ∈ range 7, g q * nsq (p.cfg.F q) = g 1 * p.φ ^ 2 + g 3 * (p.a ^ 2 + p.c ^ 2) := by
  have z : ∀ q, q ≠ 1 → q ≠ 3 → nsq (p.cfg.F q) = 0 := fun q h1 h3 => by rw [F_zero p h1 h3, nsq_zero]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, range_zero, sum_empty, z 0 (by decide) (by decide), z 2 (by decide) (by decide),
    z 4 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide), nsq_F1, nsq_F3]
  ring

theorem F2_eq : p.cfg.F2 = p.φ ^ 2 + p.a ^ 2 + p.c ^ 2 := by
  have := sum_F p (fun _ => 1)
  simp only [one_mul] at this
  show ∑ q ∈ range 7, nsq (p.cfg.F q) = _
  rw [this]; ring

theorem T_eq : ∑ I, p.cfg.t I = p.t₅ + p.t₇ := by
  have := sum_t p (fun _ => 1)
  simpa only [mul_one] using this

theorem ein_eq (h : p.Eqs) (x y : Fin 6) : ric p.cfg.f x y = 1 / 2 * cip p.cfg.H p.cfg.H x y
    + 1 / 2 * ∑ m ∈ range 6, cip (p.cfg.F (m + 1)) (p.cfg.F (m + 1)) x y
    + if x = y then 1 / 2 * ∑ I, (if x ∈ I then p.cfg.t I else 0)
      - 1 / 4 * (∑ I, p.cfg.t I + p.cfg.F2) else 0 := by
  have s1 : ∑ I, (if x ∈ I then p.cfg.t I else 0)
      = p.t₅ * (if x ∈ I₅ then 1 else 0) + p.t₇ * (if x ∈ I₇ then 1 else 0) := by
    rw [← sum_t p (fun I => if x ∈ I then 1 else 0)]
    exact sum_congr rfl fun I _ => by split_ifs <;> simp
  have s2 : ∑ m ∈ range 6, cip (p.cfg.F (m + 1)) (p.cfg.F (m + 1)) x y
      = cip (p.cfg.F 1) (p.cfg.F 1) x y + cip (p.cfg.F 3) (p.cfg.F 3) x y := by
    have z : ∀ m, m ≠ 0 → m ≠ 2 → cip (p.cfg.F (m + 1)) (p.cfg.F (m + 1)) x y = 0 := fun m h1 h3 => by
      rw [F_zero p (q := m + 1) (by omega) (by omega), cip_zero]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      range_zero, sum_empty, z 1 (by decide) (by decide), z 3 (by decide) (by decide),
      z 4 (by decide) (by decide), z 5 (by decide) (by decide)]
    show 0 + cip (p.cfg.F 1) (p.cfg.F 1) x y + 0 + cip (p.cfg.F 3) (p.cfg.F 3) x y + 0 + 0 + 0 = _
    ring
  have s3 : cip p.cfg.H p.cfg.H x y = p.h₁ ^ 2 * (if x = y ∧ x ∉ S₁ then 1 else 0)
      + p.h₂ ^ 2 * (if x = y ∧ x ∉ S₂ then 1 else 0) :=
    cip_two (m := 1) (by decide) (by decide) (by decide) _ _ x y
  have s4 : cip (p.cfg.F 3) (p.cfg.F 3) x y = p.a ^ 2 * (if x = y ∧ x ∉ S₄ then 1 else 0)
      + p.c ^ 2 * (if x = y ∧ x ∉ S₅ then 1 else 0) := by
    rw [F_three]; exact cip_two (m := 1) (by decide) (by decide) (by decide) _ _ x y
  have s5 : cip (p.cfg.F 1) (p.cfg.F 1) x y = p.φ ^ 2 * (if x = y ∧ x ∉ S₃ then 1 else 0) := by
    rw [F_one, cip_smul, cip_pv (m := 0) (by decide)]
  rw [s1, s2, s3, s4, s5, T_eq, F2_eq]
  show ric p.f x y = _
  by_cases hxy : x = y
  · subst hxy
    rw [ric_diag]
    have h1 := h.e1; have h2 := h.e2; have h3 := h.e3; have h4 := h.e4; have h5 := h.e5
    fin_cases x <;> simp [Pt.rd, S₁, S₂, S₃, S₄, S₅, I₅, I₇] <;> linarith
  · rw [ric_off p hxy]; simp [hxy]

theorem fluxB_eq (h : p.Eqs) (B : Ten 6 2) (hB : Alt B) : ip (dext p.cfg.f B) p.cfg.H
    + ∑ q ∈ range 5, ip (wedge B (p.cfg.F q)) (p.cfg.F (2 + q)) = 0 := by
  have s : ∑ q ∈ range 5, ip (wedge B (p.cfg.F q)) (p.cfg.F (2 + q))
      = ip (wedge B (p.cfg.F 1)) (p.cfg.F (2 + 1)) := by
    refine sum_eq_single 1 (fun q _ hq => ?_) (by simp)
    by_cases h3 : q = 3
    · subst h3
      rw [F_zero p (q := 2 + 3) (by decide) (by decide), ip_zero_right]
    · rw [F_zero p hq h3, wedge_zero, ip_zero_left]
  have e1 : ip (dext p.f B) p.cfg.H = p.h₁ * dext p.f B ![0, 1, 3] + p.h₂ * dext p.f B ![2, 4, 5] := by
    exact (ip_comb (dext p.f B) (perpVol S₁ 3) (perpVol S₂ 3) p.h₁ p.h₂).trans
      (congrArg₂ (fun r s => p.h₁ * r + p.h₂ * s)
        (ip_pv (I := S₁) (k := 3) (by decide) ![0, 1, 3] (by decide) (by decide) (dext_alt p.f B))
        (ip_pv (I := S₂) (k := 3) (by decide) ![2, 4, 5] (by decide) (by decide) (dext_alt p.f B)))
  have e2 : ip (wedge B (p.cfg.F 1)) (p.cfg.F (2 + 1))
      = p.a * wedge B (p.cfg.F 1) ![0, 4, 5] + p.c * wedge B (p.cfg.F 1) ![1, 2, 3] := by
    exact (congrArg (ip (wedge B (p.cfg.F 1))) (F_three p)).trans
      ((ip_comb (wedge B (p.cfg.F 1)) (perpVol S₄ 3) (perpVol S₅ 3) p.a p.c).trans
      (congrArg₂ (fun r s => p.a * r + p.c * s)
        (ip_pv (I := S₄) (k := 3) (by decide) ![0, 4, 5] (by decide) (by decide) (wedge_alt B (p.cfg.F 1)))
        (ip_pv (I := S₅) (k := 3) (by decide) ![1, 2, 3] (by decide) (by decide) (wedge_alt B (p.cfg.F 1)))))
  rw [s, e2, wedge_two_one hB, wedge_two_one hB, F_one]
  refine Eq.trans (congrArg (fun r => r + _) (e1.trans (congrArg₂ (fun r s => p.h₁ * r + p.h₂ * s)
    (d_two p B 0 1 3) (d_two p B 2 4 5)))) ?_
  have h1 : B ![1, 2] * (p.φ * p.c) = B ![1, 2] * (p.b * p.h₂ + p.P * p.h₁) := by rw [h.heq]
  have b1 := hB.two 2 1
  simp [Pt.co, br, v3, dl, b1]
  linarith

theorem fluxC0_eq : ip p.cfg.H (p.cfg.F 3) = 0 := by
  rw [F_three, ip_comb]
  have c : ∀ X Y : Ten 6 3, ip X Y = ip Y X := fun X Y => by
    unfold ip; congr 1; exact sum_congr rfl fun v _ => mul_comm _ _
  have z : ∀ S : Finset (Fin 6), S₁ ≠ S → S₂ ≠ S → ip p.cfg.H (perpVol S 3) = 0 := by
    intro S h1 h2
    rw [c]
    refine (ip_comb (perpVol S 3) (perpVol S₁ 3) (perpVol S₂ 3) p.h₁ p.h₂).trans ?_
    rw [ip_pv_ne h1.symm, ip_pv_ne h2.symm]; ring
  rw [z S₄ (by decide) (by decide), z S₅ (by decide) (by decide)]; ring

theorem fluxC_eq (h : p.Eqs) (m : ℕ) (C : Ten 6 (m + 1)) (hC : Alt C) :
    ip (dext p.cfg.f C) (p.cfg.F (2 + m)) - ip (wedge p.cfg.H C) (p.cfg.F (3 + (m + 1))) = 0 := by
  rw [F_zero p (q := 3 + (m + 1)) (by omega) (by omega), ip_zero_right, sub_zero]
  by_cases hm : m = 1
  · subst hm
    refine (congrArg (ip (dext p.f C)) (F_three p)).trans
      ((ip_comb (dext p.f C) (perpVol S₄ 3) (perpVol S₅ 3) p.a p.c).trans
      ((congrArg₂ (fun r s => p.a * r + p.c * s)
        ((ip_pv (I := S₄) (k := 3) (by decide) ![0, 4, 5] (by decide) (by decide) (dext_alt p.f C)).trans
          (d_two p C 0 4 5))
        ((ip_pv (I := S₅) (k := 3) (by decide) ![1, 2, 3] (by decide) (by decide) (dext_alt p.f C)).trans
          (d_two p C 1 2 3))).trans ?_))
    have h1 : C ![0, 1] * (p.b * p.a) = C ![0, 1] * (-p.R * p.c) := by rw [h.f3]
    have b1 := Alt.two hC 1 0
    simp [Pt.co, br, b1]
    linarith
  · rw [F_zero p (q := 2 + m) (by omega) (by omega), ip_zero_right]

/-- The configuration solves every equation of `Config.IsSolution`. -/
theorem isSolution (h : p.Eqs) : p.cfg.IsSolution where
  anti := f_anti p
  jac := f_jac p
  unim := f_unim p
  altH := H_alt p
  altF := F_alt p
  type := Or.inr fun q hq => F_zero p (by rintro rfl; exact absurd hq (by decide)) (by rintro rfl; exact absurd hq (by decide))
  sign := fun _ => one_pow 2
  t9 := by
    show (if (univ : Finset (Fin 6)) = I₅ then p.t₅ else 0) + (if (univ : Finset (Fin 6)) = I₇ then p.t₇ else 0) = 0
    rw [if_neg (by decide), if_neg (by decide)]; ring
  dbrane := fun I hI => by
    have h5 : ¬ I = I₅ := fun e => hI (Or.inl e)
    have h7 : ¬ I = I₇ := fun e => hI (Or.inr e)
    show (if I = I₅ then p.t₅ else 0) + (if I = I₇ then p.t₇ else 0) ≤ 0
    rw [if_neg h5, if_neg h7]; simp
  projf := projf p
  projH := projH p
  projF := projF p
  L1 := by
    rw [T_eq, F2_eq]; show 4 * (1 : ℝ) = _
    linarith [h.lam]
  L2 := by
    have e : ∑ I, (6 - ((Iᶜ).card : ℝ)) * p.cfg.t I = 2 * p.t₅ + 4 * p.t₇ := by
      rw [sum_congr rfl fun I _ => mul_comm (6 - ((Iᶜ).card : ℝ)) (p.cfg.t I), sum_t p, par1.1.1, par1.1.2]
      push_cast; ring
    rw [e, nsq_H, sum_F p (fun q => 5 - (q : ℝ))]
    push_cast; linarith [h.dil]
  ein := ein_eq p h
  bi0 := fun v => by
    rw [src_eq, pv_deg (I := I₅) (k := 1) (by decide), pv_deg (I := I₇) (k := 1) (by decide)]; simp
  bi1 := bi1_eq p h
  bi2 := fun v => by
    rw [src_eq, pv_deg (I := I₅) (k := 3) (by decide), pv_deg (I := I₇) (k := 3) (by decide),
      F_zero p (q := 2) (by decide) (by decide), F_zero p (q := 0) (by decide) (by decide), dext_zero, wedge_zero]
    simp
  bi3 := bi3_eq p h
  bi4 := fun v => by
    rw [src_eq, pv_deg (I := I₅) (k := 5) (by decide), pv_deg (I := I₇) (k := 5) (by decide),
      F_zero p (q := 4) (by decide) (by decide), F_zero p (q := 2) (by decide) (by decide), dext_zero, wedge_zero]
    simp
  bi5 := bi5_eq p
  dH := dH_eq p h
  fluxB := fluxB_eq p h
  fluxC0 := fluxC0_eq p
  fluxC := fluxC_eq p h

end QGdSEx
#print axioms QGdSEx.isSolution
