import QGdSDualC

/-! # The T-dual configuration solves the O4 system: norms, Einstein, flux equations; no central direction in `g₀` -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {n m : ℕ}

theorem ip_wz (A : Ten n m) {B : Ten n m} (h : B = 0) : ip A B = 0 := by rw [h, ip_zero_right]
theorem dz {f : Fin n → Fin n → Fin n → ℝ} {A : Ten n (m + 1)} (h : A = 0) : dext f A = 0 := by
  rw [h]; exact dext_zero_form
theorem wz {p q : ℕ} (A : Ten n p) {B : Ten n q} (h : B = 0) : wedge A B = 0 := by rw [h, wedge_zero]
theorem cip_smul_r (r : ℝ) (A B : Ten n (m + 1)) (x y) : cip A (fun v => r * B v) x y = r * cip A B x y := by
  unfold cip; rw [mul_left_comm, mul_sum univ _ r]; congr 1; exact sum_congr rfl fun v _ => by ring

theorem s5a {G : Ten n 5} (hG : Alt G) (a b c d e) : G ![a, b, c, d, e] = -G ![b, a, c, d, e] := by
  rw [← hG.swap ![b, a, c, d, e] (i := 0) (j := 1) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl
theorem s5b {G : Ten n 5} (hG : Alt G) (a b c d e) : G ![a, b, c, d, e] = -G ![a, c, b, d, e] := by
  rw [← hG.swap ![a, c, b, d, e] (i := 1) (j := 2) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl
theorem s5c {G : Ten n 5} (hG : Alt G) (a b c d e) : G ![a, b, c, d, e] = -G ![a, b, d, c, e] := by
  rw [← hG.swap ![a, b, d, c, e] (i := 2) (j := 3) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl
theorem s5d {G : Ten n 5} (hG : Alt G) (a b c d e) : G ![a, b, c, d, e] = -G ![a, b, c, e, d] := by
  rw [← hG.swap ![a, b, c, e, d] (i := 3) (j := 4) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl

theorem mv3 {G : Ten n (m + 3)} (hG : Alt G) (i j x) (u : Fin m → Fin n) :
    G (Fin.cons i (Fin.cons j (Fin.cons x u))) = G (Fin.cons x (Fin.cons i (Fin.cons j u))) := by
  have h1 := congrFun (i2_swap (G := fun v : Fin (m + 2) → Fin n => G (Fin.cons i v)) (hG.contract i) j x) u
  have h2 := congrFun (i2_swap (m := m + 1) hG i x) (Fin.cons j u)
  have h1' : G (Fin.cons i (Fin.cons j (Fin.cons x u))) = (-1) * G (Fin.cons i (Fin.cons x (Fin.cons j u))) := h1
  have h2' : G (Fin.cons i (Fin.cons x (Fin.cons j u))) = (-1) * G (Fin.cons x (Fin.cons i (Fin.cons j u))) := h2
  rw [h1', h2']; ring

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

namespace Sys5
variable (s : Sys5 {4, 5} f H F J Λ t) (hc : ∀ a b, f a 5 b = 0)
include s

/-! ## Norms -/

theorem W2ncv {v} (h : ∀ i, v i ≠ 5) : W2 F v = F 3 (Fin.cons 5 v) := by
  show F 3 (Fin.cons 5 v) - eW 5 (F 1) v = _
  rw [eW_nc 5 (s.E.altF 1) h, sub_zero]

theorem n5 : nsq (F 5) = cip (F 5) (F 5) 5 5 := nsq_eq_cip (s.E.altF 5) 5 s.F5nc

theorem F3_55 (u) : F 3 (Fin.cons 5 (Fin.cons 5 u)) = 0 :=
  (s.E.altF 3).eq_zero (i := 0) (j := 1) (by decide) rfl
theorem F5_55 (u) : F 5 (Fin.cons 5 (Fin.cons 5 u)) = 0 :=
  (s.E.altF 5).eq_zero (i := 0) (j := 1) (by decide) rfl
theorem W4_55 (u) : W4 F (Fin.cons 5 (Fin.cons 5 u)) = 0 :=
  s.altW4.eq_zero (i := 0) (j := 1) (by decide) rfl
theorem W4_5x5 (x u) : W4 F (Fin.cons 5 (Fin.cons x (Fin.cons 5 u))) = 0 :=
  s.altW4.eq_zero (i := 0) (j := 2) (by decide) rfl
theorem F5_5x5 (x u) : F 5 (Fin.cons 5 (Fin.cons x (Fin.cons 5 u))) = 0 :=
  (s.E.altF 5).eq_zero (i := 0) (j := 2) (by decide) rfl

theorem cW2 : cip (W2 F) (W2 F) 5 5 = nsq (F 1) := by
  unfold cip nsq ip
  refine congrArg₂ (· * ·) rfl (sum_congr rfl fun u _ => ?_)
  rw [s.W2c]; ring

theorem nW2 : nsq (W2 F) = nsq (F 1) + cip (F 3) (F 3) 5 5 := by
  have h := ip_nc s.altW2 s.altW2 s.altQ s.altQ 5 (fun v hv => by rw [s.W2ncv hv])
  have z : cip (fun u : Fin 2 → Fin 6 => F 3 (Fin.cons 5 u)) (fun u => F 3 (Fin.cons 5 u)) 5 5 = 0 :=
    cip_z _ _ s.F3_55
  have h' : nsq (W2 F) = cip (F 3) (F 3) 5 5 + cip (W2 F) (W2 F) 5 5
    - cip (fun u : Fin 2 → Fin 6 => F 3 (Fin.cons 5 u)) (fun u => F 3 (Fin.cons 5 u)) 5 5 := h
  rw [h', z, s.cW2]; ring

theorem cW4 : cip (W4 F) (W4 F) 5 5 = nsq (F 3) - cip (F 3) (F 3) 5 5 := by
  have h := ip_nc (s.altW4.contract 5) (s.altW4.contract 5) (s.E.altF 3) (s.E.altF 3) 5
    (fun v hv => by rw [s.W4c hv]; ring)
  have z : cip (fun u : Fin 3 → Fin 6 => W4 F (Fin.cons 5 u)) (fun u => W4 F (Fin.cons 5 u)) 5 5 = 0 :=
    cip_z _ _ s.W4_55
  have h' : cip (W4 F) (W4 F) 5 5 = nsq (F 3)
    + cip (fun u : Fin 3 → Fin 6 => W4 F (Fin.cons 5 u)) (fun u => W4 F (Fin.cons 5 u)) 5 5
    - cip (F 3) (F 3) 5 5 := h
  rw [h', z]; ring

theorem nW4 : nsq (W4 F) = nsq (F 5) + nsq (F 3) - cip (F 3) (F 3) 5 5 := by
  have h := ip_nc s.altW4 s.altW4 s.altP s.altP 5 (fun v hv => by rw [s.W4nc hv])
  have z : cip (fun u : Fin 4 → Fin 6 => F 5 (Fin.cons 5 u)) (fun u => F 5 (Fin.cons 5 u)) 5 5 = 0 :=
    cip_z _ _ s.F5_55
  have h' : nsq (W4 F) = cip (F 5) (F 5) 5 5 + cip (W4 F) (W4 F) 5 5
    - cip (fun u : Fin 4 → Fin 6 => F 5 (Fin.cons 5 u)) (fun u => F 5 (Fin.cons 5 u)) 5 5 := h
  rw [h', z, s.cW4, s.n5]; ring

theorem nHd : nsq (Hd f H) = nsq H + cip (Hd f H) (Hd f H) 5 5 - cip H H 5 5 :=
  ip_nc s.altHd s.altHd s.E.altH s.E.altH 5 (fun v hv => by rw [s.Hdnc hv])

/-- `⟨ι_xι_y…⟩`: contraction of `F₅` with a direction different from `e_5`. -/
theorem c5i {i} (hi : i ≠ 5) : cip (F 5) (F 5) 5 i = 0 := by
  unfold cip; rw [sum_eq_zero, mul_zero]
  intro v _
  by_cases h : ∃ j, v j = 5
  · obtain ⟨j, hj⟩ := h
    rw [(s.E.altF 5).eq_zero (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm (by simp [hj]), zero_mul]
  · push Not at h; rw [s.F5nc _ (ncc hi h), mul_zero]

include hc

theorem cHd : cip (Hd f H) (Hd f H) 5 5 = 1 / 2 * ∑ a, ∑ b, f 5 a b * f 5 a b := by
  rw [cip3]; simp only [s.Hd5 hc]

theorem ric5 (y) : ric f 5 y = 1 / 4 * ∑ a, ∑ b, f 5 a b * f y a b := by
  unfold ric; simp only [hc, zero_mul, sum_const_zero]; ring

/-! ## (L1), (L2) and the Einstein equations -/

theorem ein55 : 1 / 4 * ∑ a, ∑ b, f 5 a b * f 5 a b = 1 / 2 * cip H H 5 5 + 1 / 2 * (cip (F 3) (F 3) 5 5
    + nsq (F 5)) + 1 / 4 * t - 1 / 4 * (nsq (F 1) + nsq (F 3) + nsq (F 5)) := by
  have h := s.ein 5 5
  rw [s.ric5 hc, if_pos rfl, if_pos (by decide), cip1, s.F1_5, ← s.n5] at h
  linarith

theorem dL1 : 4 * Λ = t - (nsq (W2 F) + nsq (W4 F)) := by
  have h := s.E.L1; rw [s.nsum] at h; rw [s.nW2, s.nW4]; linarith

theorem dL2 : 0 = t + 2 * nsq (Hd f H) - (3 * nsq (W2 F) + 1 * nsq (W4 F)) := by
  obtain ⟨h1, h2⟩ := s.traces
  have h := s.ein55 hc
  rw [s.nHd, s.cHd hc, s.nW2, s.nW4]; linarith

theorem dE55 : ric (fd f H) 5 5 = 1 / 2 * cip (Hd f H) (Hd f H) 5 5
    + 1 / 2 * (cip (W2 F) (W2 F) 5 5 + cip (W4 F) (W4 F) 5 5) - 1 / 4 * (t + (nsq (W2 F) + nsq (W4 F))) := by
  have r : ric (fd f H) 5 5 = 1 / 2 * cip H H 5 5 := by
    rw [cip3]; unfold ric; simp only [s.fd_2 hc, s.fd_5, zero_mul, sum_const_zero]; ring
  have h := s.ein55 hc
  rw [r, s.cHd hc, s.cW2, s.cW4, s.nW2, s.nW4]; linarith

theorem dE5 {y} (hy : y ≠ 5) : ric (fd f H) 5 y = 1 / 2 * cip (Hd f H) (Hd f H) 5 y
    + 1 / 2 * (cip (W2 F) (W2 F) 5 y + cip (W4 F) (W4 F) 5 y) := by
  have r : ric (fd f H) 5 y = 1 / 4 * ∑ a, ∑ b, f y a b * H ![a, b, 5] := by
    have : ∀ a b, fd f H 5 a b * fd f H y a b = f y a b * H ![a, b, 5] := fun a b => by
      rw [s.fd_5, fd_n hy, s.E.altH.s3b a b 5, s.E.altH.s3a a 5 b]; ring
    unfold ric; simp only [s.fd_2 hc, this, zero_mul, sum_const_zero]; ring
  have h1 : cip (Hd f H) (Hd f H) 5 y = 1 / 2 * ∑ a, ∑ b, f 5 a b * H ![a, b, y] := by
    rw [cip3]; congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [s.Hd5 hc]
    by_cases ha : a = 5
    · rw [ha, hc]; ring
    by_cases hb : b = 5
    · rw [hb, s.hc' hc]; ring
    rw [s.Hdn hy ha hb, s.E.altH.s3b a b y, s.E.altH.s3a a y b]; ring
  have h2 : cip (W2 F) (W2 F) 5 y = -∑ b, F 1 ![b] * F 3 ![5, y, b] := by
    rw [cip2, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [s.W25]
    by_cases ha : a = 5
    · rw [ha, s.F1_5]; ring
    · rw [s.W2nc hy ha]; ring
  have h2' : ∑ b, F 1 ![b] * F 3 ![y, 5, b] = -∑ b, F 1 ![b] * F 3 ![5, y, b] := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun b _ => by rw [(s.E.altF 3).s3a y 5 b]; ring
  have h4 : cip (W4 F) (W4 F) 5 y = -ip (F 3) (i2 (F 5) 5 y) := by
    have h := ip_nc (s.altW4.contract 5) (s.altW4.contract y) (alt_smul (-1) (s.E.altF 3))
      (alt_i2 (s.E.altF 5) 5 y) 5 (fun v hv => by
        rw [s.W4c hv, s.W4nc (ncc hy hv)]; show _ = -1 * F 3 v * F 5 (Fin.cons 5 (Fin.cons y v)); ring)
    have z1 : cip (fun u : Fin 3 → Fin 6 => W4 F (Fin.cons 5 u)) (fun u => W4 F (Fin.cons y u)) 5 5 = 0 :=
      cip_z _ _ s.W4_55
    have z2 : cip (fun v => -1 * F 3 v) (i2 (F 5) 5 y) 5 5 = 0 := cip_z' _ _ (s.F5_5x5 y)
    rw [z1, z2, ip_smul_l] at h
    have h' : cip (W4 F) (W4 F) 5 y = -1 * ip (F 3) (i2 (F 5) 5 y) + 0 - 0 := h
    rw [h']; ring
  have k := s.KB 5 y
  rw [h2', i2_swap (s.E.altF 5) y 5, ip_smul_r] at k
  rw [r, h1, h2, h4]; linarith

theorem dExy {x y} (hx : x ≠ 5) (hy : y ≠ 5) : ric (fd f H) x y = 1 / 2 * cip (Hd f H) (Hd f H) x y
    + 1 / 2 * (cip (W2 F) (W2 F) x y + cip (W4 F) (W4 F) x y) + if x = y then (if x = 4 then 1 / 2 * t else 0)
      - 1 / 4 * (t + (nsq (W2 F) + nsq (W4 F))) else 0 := by
  have h := s.ein x y
  have r : ric (fd f H) x y = ric f x y - 1 / 2 * ∑ c, H ![5, x, c] * H ![5, y, c]
      + 1 / 2 * ∑ c, f 5 x c * f 5 y c := by
    have t1 : ∑ a, ∑ c, fd f H a x c * fd f H c y a = ∑ a, ∑ c, f a x c * f c y a := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      by_cases ha : a = 5
      · rw [ha, s.fd_3 hc, s.hc' hc]; ring
      by_cases hc5 : c = 5
      · rw [hc5, s.fd_3 hc, s.hc' hc]; ring
      rw [fd_n ha, fd_n hc5]
    have t2 := sum_except 5 (fun a => ∑ c, fd f H a x c * fd f H a y c) (fun a => ∑ c, f a x c * f a y c)
      (fun a ha => by simp only [fd_n ha])
    have t3 : ∑ b, ∑ c, fd f H x b c * fd f H y b c = ∑ b, ∑ c, f x b c * f y b c := by
      simp only [fd_n hx, fd_n hy]
    simp only [s.fd_5] at t2
    unfold ric; rw [t1, t2, t3]; ring
  have h1 : cip (Hd f H) (Hd f H) x y = cip H H x y + ∑ c, f 5 x c * f 5 y c
      - ∑ c, H ![5, x, c] * H ![5, y, c] := by
    have k := ip_nc (s.altHd.contract x) (s.altHd.contract y) (s.E.altH.contract x) (s.E.altH.contract y) 5
      (fun v hv => by rw [s.Hdnc (ncc hx hv), s.Hdnc (ncc hy hv)])
    rw [cip2', cip2'] at k
    have k' : cip (Hd f H) (Hd f H) x y = cip H H x y + ∑ c, Hd f H ![x, 5, c] * Hd f H ![y, 5, c]
      - ∑ c, H ![x, 5, c] * H ![y, 5, c] := k
    rw [k']
    congr 1
    · congr 1; exact sum_congr rfl fun c _ => by rw [s.Hd_5 hc, s.Hd_5 hc]; ring
    · exact sum_congr rfl fun c _ => by rw [s.E.altH.s3a x 5 c, s.E.altH.s3a y 5 c]; ring
  have h2 : cip (W2 F) (W2 F) x y = ∑ a, F 3 ![5, x, a] * F 3 ![5, y, a] + cip (F 1) (F 1) x y := by
    rw [cip2, sum_except 5 (fun a => W2 F ![x, a] * W2 F ![y, a]) (fun a => F 3 ![5, x, a] * F 3 ![5, y, a])
      (fun a ha => by rw [s.W2nc hx ha, s.W2nc hy ha]), s.W2_5, s.W2_5, cip1,
      (s.E.altF 3).eq_zero (v := ![5, x, 5]) (i := 0) (j := 2) (by decide) rfl]; ring
  have h3 : cip (F 5) (F 5) x y = ip (i2 (F 5) 5 x) (i2 (F 5) 5 y) := by
    have k := ip_cut ((s.E.altF 5).contract x) ((s.E.altF 5).contract y) 5
      (fun v hv => by rw [s.F5nc _ (ncc hx hv), zero_mul])
    have k' : cip (F 5) (F 5) x y = ip (i2 (F 5) x 5) (i2 (F 5) y 5) := k
    rw [k', i2_swap (s.E.altF 5) x 5, i2_swap (s.E.altF 5) y 5, ip_smul_l, ip_smul_r]; ring
  have h4 : cip (W4 F) (W4 F) x y = cip (F 5) (F 5) x y + cip (F 3) (F 3) x y
      - ∑ a, F 3 ![5, x, a] * F 3 ![5, y, a] := by
    have k := ip_nc (s.altW4.contract x) (s.altW4.contract y) (alt_i2 (s.E.altF 5) 5 x)
      (alt_i2 (s.E.altF 5) 5 y) 5 (fun v hv => by rw [s.W4nc (ncc hx hv), s.W4nc (ncc hy hv)]; rfl)
    have z : cip (i2 (F 5) 5 x) (i2 (F 5) 5 y) 5 5 = 0 := cip_z _ _ (s.F5_5x5 x)
    have k2 := ip_nc (alt_i2 s.altW4 x 5) (alt_i2 s.altW4 y 5) ((s.E.altF 3).contract x)
      ((s.E.altF 3).contract y) 5 (fun v hv => by
        have e : ∀ {x}, x ≠ 5 → i2 (W4 F) x 5 v = F 3 (Fin.cons x v) := fun {x} hx => by
          rw [i2_swap s.altW4 x 5]
          show (-1) * W4 F (Fin.cons 5 (Fin.cons x v)) = _
          rw [s.W4c (ncc hx hv)]; ring
        rw [e hx, e hy])
    have z2 : cip (i2 (W4 F) x 5) (i2 (W4 F) y 5) 5 5 = 0 :=
      cip_z _ _ fun u => s.altW4.eq_zero (i := 1) (j := 2) (by decide) rfl
    have k' : cip (W4 F) (W4 F) x y = ip (i2 (F 5) 5 x) (i2 (F 5) 5 y)
      + ip (i2 (W4 F) x 5) (i2 (W4 F) y 5) - cip (i2 (F 5) 5 x) (i2 (F 5) 5 y) 5 5 := k
    rw [cip2', cip2'] at k2
    have k3 : ip (i2 (W4 F) x 5) (i2 (W4 F) y 5) = cip (F 3) (F 3) x y
      + cip (i2 (W4 F) x 5) (i2 (W4 F) y 5) 5 5 - ∑ a, F 3 ![x, 5, a] * F 3 ![y, 5, a] := by
      rw [cip2']; exact k2
    rw [k', z, k3, z2, h3]
    have : ∑ a, F 3 ![x, 5, a] * F 3 ![y, 5, a] = ∑ a, F 3 ![5, x, a] * F 3 ![5, y, a] :=
      sum_congr rfl fun a _ => by rw [(s.E.altF 3).s3a x 5 a, (s.E.altF 3).s3a y 5 a]; ring
    rw [this]; ring
  have hI : (x ∈ ({4, 5} : Finset (Fin 6))) ↔ x = 4 := by simp [hx]
  simp only [hI] at h
  rw [r, h, h1, h2, h4, s.nW2, s.nW4]
  by_cases hxy : x = y
  · simp only [if_pos hxy]; ring
  · simp only [if_neg hxy]; ring

end Sys5
end QGdS
#print axioms QGdS.Sys5.dL2
#print axioms QGdS.Sys5.dE5
#print axioms QGdS.Sys5.dExy
