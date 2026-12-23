import QGdSToCfg

/-! # Exterior derivatives in components for the algebra of `QGdSToCfg`; comparison of forms on ordered indices -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx

variable (p : Pt)

theorem d_one (A : Ten 6 1) (a b : Fin 6) : dext p.f A ![a, b] = -p.sf a b (fun u => A ![u]) := by
  rw [dext_one (f_anti p), sumf p a b (fun u => A ![u])]

theorem d_two (A : Ten 6 2) (a b c : Fin 6) : dext p.f A ![a, b, c]
    = -(p.sf a b (fun u => A ![u, c]) + p.sf b c (fun u => A ![u, a]) + p.sf c a (fun u => A ![u, b])) := by
  rw [dext_two (f_anti p)]
  simp only [sum_add_distrib]
  rw [sumf p a b (fun u => A ![u, c]), sumf p b c (fun u => A ![u, a]), sumf p c a (fun u => A ![u, b])]

theorem d_three {A : Ten 6 3} (hA : Alt A) (a b c e : Fin 6) : dext p.f A ![a, b, c, e]
    = -(p.sf a b (fun u => A ![u, c, e]) - p.sf a c (fun u => A ![u, b, e]) + p.sf a e (fun u => A ![u, b, c])
      + p.sf b c (fun u => A ![u, a, e]) - p.sf b e (fun u => A ![u, a, c]) + p.sf c e (fun u => A ![u, a, b])) := by
  rw [dext_three (f_anti p) hA]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sumf p a b (fun u => A ![u, c, e]), sumf p a c (fun u => A ![u, b, e]), sumf p a e (fun u => A ![u, b, c]),
    sumf p b c (fun u => A ![u, a, e]), sumf p b e (fun u => A ![u, a, c]), sumf p c e (fun u => A ![u, a, b])]

theorem d_four {A : Ten 6 4} (hA : Alt A) (a b c d e : Fin 6) : dext p.f A ![a, b, c, d, e]
    = -(p.sf a b (fun u => A ![u, c, d, e]) - p.sf a c (fun u => A ![u, b, d, e]) + p.sf a d (fun u => A ![u, b, c, e])
      - p.sf a e (fun u => A ![u, b, c, d]) + p.sf b c (fun u => A ![u, a, d, e]) - p.sf b d (fun u => A ![u, a, c, e])
      + p.sf b e (fun u => A ![u, a, c, d]) + p.sf c d (fun u => A ![u, a, b, e]) - p.sf c e (fun u => A ![u, a, b, d])
      + p.sf d e (fun u => A ![u, a, b, c])) := by
  rw [dext_four (f_anti p) hA]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sumf p a b (fun u => A ![u, c, d, e]), sumf p a c (fun u => A ![u, b, d, e]),
    sumf p a d (fun u => A ![u, b, c, e]), sumf p a e (fun u => A ![u, b, c, d]),
    sumf p b c (fun u => A ![u, a, d, e]), sumf p b d (fun u => A ![u, a, c, e]),
    sumf p b e (fun u => A ![u, a, c, d]), sumf p c d (fun u => A ![u, a, b, e]),
    sumf p c e (fun u => A ![u, a, b, d]), sumf p d e (fun u => A ![u, a, b, c])]

/-- ordered quintuples -/
def W5 : Fin 6 → Fin 5 → Fin 6 := ![![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 2, 4, 5], ![0, 1, 3, 4, 5],
  ![0, 2, 3, 4, 5], ![1, 2, 3, 4, 5]]
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem all5 : ∀ a b c d e : Fin 6, (a < b ∧ b < c ∧ c < d ∧ d < e) → ∃ i, ![a, b, c, d, e] = W5 i := by decide +kernel
theorem mono5 : ∀ i, StrictMono (W5 i) := by
  intro i; rw [Fin.strictMono_iff_lt_succ]; revert i; decide +kernel

theorem al2 (v : Fin 2 → Fin 6) (hv : StrictMono v) : ∃ i, v = W2 i := by
  have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e]; exact all2 _ _ (hv (by decide))
theorem al3 (v : Fin 3 → Fin 6) (hv : StrictMono v) : ∃ i, v = W3 i := by
  have e : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [e]; exact all3 _ _ _ (hv (by decide)) (hv (by decide))
theorem al4 (v : Fin 4 → Fin 6) (hv : StrictMono v) : ∃ i, v = W4 i := by
  have e : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  rw [e]; exact all4 _ _ _ _ (hv (by decide)) (hv (by decide)) (hv (by decide))
theorem al5 (v : Fin 5 → Fin 6) (hv : StrictMono v) : ∃ i, v = W5 i := by
  have e : v = ![v 0, v 1, v 2, v 3, v 4] := by funext i; fin_cases i <;> rfl
  rw [e]; exact all5 _ _ _ _ _ ⟨hv (by decide), hv (by decide), hv (by decide), hv (by decide)⟩

/-- Two forms are equal if they agree on a list of all ordered indices. -/
theorem ext_list {n k N : ℕ} (w : Fin N → Fin k → Fin n) (ha : ∀ v : Fin k → Fin n, StrictMono v → ∃ i, v = w i)
    {A B : Ten n k} (hA : Alt A) (hB : Alt B) (h : ∀ i, A (w i) = B (w i)) (v) : A v = B v :=
  ext_sorted hA hB (fun v hv => by obtain ⟨i, rfl⟩ := ha v hv; exact h i) v

/-- a volume form at an ordered index -/
theorem pv_at {n k : ℕ} (I : Finset (Fin n)) (w : Fin k → Fin n) (hw : StrictMono w) :
    perpVol I k w = if univ.image w = Iᶜ then 1 else 0 := by
  have hc : (((univ.image w)ᶜ)ᶜ).card = k := by
    rw [compl_compl, card_image_of_injective _ hw.injective]; simp
  have he : ⇑((((univ.image w)ᶜ)ᶜ).orderEmbOfFin hc) = w :=
    emb_eq hc w (fun l => by rw [compl_compl]; exact mem_image_of_mem _ (mem_univ _)) hw
  split_ifs with h
  · have h' : (univ.image w)ᶜ = I := by rw [h, compl_compl]
    have := perpVol_self ((univ.image w)ᶜ) hc
    rw [he, h'] at this; exact this
  · have := perpVol_ne (I := (univ.image w)ᶜ) (J := I) (fun e => h (by rw [← e, compl_compl])) hc
    rwa [he] at this

theorem src3 : ∀ i : Fin 20, p.cfg.src 3 (W3 i) = if i = 19 then p.t₆ else 0 := by
  intro i
  have k : ∀ i : Fin 20, (univ.image (W3 i) = I₆ᶜ ↔ i = 19) := by decide +kernel
  rw [src_eq, pv_deg (I := I₄) (k := 3) (by decide), pv_at I₆ _ (mono3 i)]
  simp only [k, Pi.zero_apply, mul_zero, zero_add, mul_ite, mul_one]

theorem src5 : ∀ i : Fin 6, p.cfg.src 5 (W5 i) = if i = 2 then p.t₄ else 0 := by
  intro i
  have k : ∀ i : Fin 6, (univ.image (W5 i) = I₄ᶜ ↔ i = 2) := by decide +kernel
  rw [src_eq, pv_deg (I := I₆) (k := 5) (by decide), pv_at I₄ _ (mono5 i)]
  simp only [k, Pi.zero_apply, mul_zero, add_zero, mul_ite, mul_one]

theorem src_alt (k : ℕ) : Alt (p.cfg.src k) := by
  intro v σ
  rw [src_eq, src_eq, pv_alt I₄ k, pv_alt I₆ k]; ring

end QGdSTo
#print axioms QGdSTo.src3
#print axioms QGdSTo.d_four
