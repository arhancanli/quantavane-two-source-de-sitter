import QGdSTwFrame
import QGdSTwCmp

/-! # Theorem 4 (class s55): the system with two sets of O5-planes, along `e₁ e₂` and along `e₃ e₄`

Indices in Lean are the paper's minus one: the sets are `{0,1}` and `{2,3}`, the common transverse directions are `4, 5`. -/

namespace QGdS
open Finset
set_option maxHeartbeats 1000000

/-- Type IIB with two sets of O5-planes along `I` and `K`; `J` are the sources in the Bianchi identities. -/
structure Sys55 (I K : Finset (Fin 6)) (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q)
    (J : (q : ℕ) → Ten 6 q) (Λ t1 t2 : ℝ) : Prop where
  E : Eqs f H F (fun x y => if x = y then (if x ∈ I then t1 else 0) + (if x ∈ K then t2 else 0) else 0) J Λ
    (t1 + t2) (2 * (t1 + t2))
  Fe : ∀ q, Even q → F q = 0
  J2 : ∀ v, J 2 v = 0
  J4 : ∀ v, (∃ i, v i ∈ I) → (∃ i, v i ∈ K) → J 4 v = 0
  pf : ∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0
  pf' : ∀ a b c, Odd (legs K ![a, b, c]) → f a b c = 0
  pH : ∀ v, Odd (legs I v + 1) → H v = 0
  pH' : ∀ v, Odd (legs K v + 1) → H v = 0
  p1 : ∀ v, Odd (legs I v + 1) → F 1 v = 0
  p1' : ∀ v, Odd (legs K v + 1) → F 1 v = 0
  p3 : ∀ v, Odd (legs I v + 0) → F 3 v = 0
  p3' : ∀ v, Odd (legs K v + 0) → F 3 v = 0
  p5 : ∀ v, Odd (legs I v + 1) → F 5 v = 0
  p5' : ∀ v, Odd (legs K v + 1) → F 5 v = 0

section
variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t1 t2 : ℝ}

theorem Sys55.rotate {I I' K K' : Finset (Fin 6)} (s : Sys55 I K f H F J Λ t1 t2) {R : Fin 6 → Fin 6 → ℝ} (hR : Orth R)
    (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0) (hb' : ∀ a b, (a ∈ K' ↔ b ∈ K) ∨ R a b = 0) :
    Sys55 I' K' (rotf R f) (rot R H) (fun q => rot R (F q)) (fun q => rot R (J q)) Λ t1 t2 := by
  refine ⟨?_, fun q hq => ?_, fun v => ?_, rot_meet2 hb hb' s.J4, rotf_par hb s.pf, rotf_par hb' s.pf', rot_par hb s.pH,
    rot_par hb' s.pH', rot_par hb s.p1, rot_par hb' s.p1', rot_par hb s.p3, rot_par hb' s.p3', rot_par hb s.p5,
    rot_par hb' s.p5'⟩
  · have e := s.E.rotate hR
    convert e using 1
    funext x y
    exact (conj_diag hR (two_blocks hb hb' t1 t2) x y).symm
  · funext v; show rot R (F q) v = 0; rw [s.Fe q hq, rot_zero]
  · show rot R (J 2) v = 0; rw [show J 2 = 0 from funext s.J2, rot_zero]

namespace Sys55
variable {I K : Finset (Fin 6)} (s : Sys55 I K f H F J Λ t1 t2)
include s

theorem nsum : ∑ q ∈ range 7, nsq (F q) = nsq (F 1) + nsq (F 3) + nsq (F 5) := by
  simp only [sum_range_succ, sum_range_zero, s.Fe 0 (by decide), s.Fe 2 (by decide), s.Fe 4 (by decide),
    s.Fe 6 (by decide), nsq_zero]
  ring

/-- Equations (tr5). -/
theorem traces : t1 + t2 = 8 * Λ + nsq H + nsq (F 3) + 2 * nsq (F 5) ∧ nsq (F 1) = 4 * Λ + nsq H + nsq (F 5) := by
  have h1 := s.E.L1; have h2 := s.E.L2
  rw [s.nsum] at h1
  simp only [sum_range_succ, sum_range_zero, s.Fe 0 (by decide), s.Fe 2 (by decide), s.Fe 4 (by decide),
    s.Fe 6 (by decide), nsq_zero] at h2
  push_cast at h2
  exact ⟨by linarith, by linarith⟩

theorem ein (x) : ric f x x = 1 / 2 * cip H H x x + 1 / 2 * (F 1 ![x] ^ 2
    + cip (F 3) (F 3) x x + cip (F 5) (F 5) x x) + 1 / 2 * ((if x ∈ I then t1 else 0) + (if x ∈ K then t2 else 0))
      - 1 / 4 * (t1 + t2 + (nsq (F 1) + nsq (F 3) + nsq (F 5))) := by
  rw [s.E.ein x x, s.nsum, if_pos rfl, if_pos rfl]
  have e : ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x x
      = cip (F 1) (F 1) x x + cip (F 3) (F 3) x x + cip (F 5) (F 5) x x := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero]
    have a2 : cip (F (1 + 1)) (F (1 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (1 + 1) = 0 from s.Fe 2 (by decide)]; rfl
    have a4 : cip (F (3 + 1)) (F (3 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (3 + 1) = 0 from s.Fe 4 (by decide)]; rfl
    have a6 : cip (F (5 + 1)) (F (5 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (5 + 1) = 0 from s.Fe 6 (by decide)]; rfl
    rw [a2, a4, a6]
    show 0 + cip (F 1) (F 1) x x + 0 + cip (F 3) (F 3) x x + 0 + cip (F 5) (F 5) x x + 0 = _
    ring
  rw [e, cip1]; ring

/-- The `H` equation in components. -/
theorem KB (i j) : -(1 / 2) * ∑ a, ∑ b, f i a b * H ![a, b, j] + 1 / 2 * ∑ b, F 1 ![b] * F 3 ![i, j, b]
      + 1 / 2 * ip (F 3) (i2 (F 5) i j)
    - (-(1 / 2) * ∑ a, ∑ b, f j a b * H ![a, b, i] + 1 / 2 * ∑ b, F 1 ![b] * F 3 ![j, i, b]
      + 1 / 2 * ip (F 3) (i2 (F 5) j i)) = 0 := by
  have h := asym_zero (fun w : Fin 2 → Fin 6 => -(1 / 2) * (∑ a, ∑ b, f (w 0) a b * H ![a, b, w 1])
    + 1 / 2 * (∑ b, F 1 ![b] * F 3 ![w 0, w 1, b]) + 1 / 2 * ip (F 3) (i2 (F 5) (w 0) (w 1)))
    (fun C hC => ?_) ![i, j]
  · rw [asym_two] at h; exact h
  have e := s.E.fluxB C hC
  simp only [sum_range_succ, sum_range_zero, s.Fe 0 (by decide), s.Fe 2 (by decide), s.Fe 4 (by decide),
    wedge_zero, ip_zero_left] at e
  have a1 : ip (dext f C) H = _ := adj1 C s.E.altH
  have a2 : ip (wedge C (F 1)) (F (2 + 1)) = _ := ip_wedge_l C (F 1) (G := F 3) (s.E.altF 3)
  have a3 : ip (wedge C (F 3)) (F (2 + 3)) = _ := ip_wedge_l C (F 3) (G := F 5) (s.E.altF 5)
  have b2 : ∀ u : Fin 2 → Fin 6, ip (F 1) (fun w => F 3 (Fin.append u w : Fin (2 + 1) → Fin 6))
      = ∑ b, F 1 ![b] * F 3 ![u 0, u 1, b] := by
    intro u; rw [ip1]
    refine sum_congr rfl fun b _ => congrArg₂ (· * ·) rfl (congrArg (F 3) (funext fun k => ?_))
    fin_cases k <;> rfl
  have b3 : ∀ u : Fin 2 → Fin 6, ip (F 3) (fun w => F 5 (Fin.append u w : Fin (2 + 3) → Fin 6))
      = ip (F 3) (i2 (F 5) (u 0) (u 1)) := by
    intro u; congr 1; funext w; refine congrArg (F 5) (funext fun k => ?_)
    fin_cases k <;> rfl
  simp only [b2] at a2; simp only [b3] at a3
  rw [a1, a2, a3] at e
  rw [lin3]
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [f2] at e; linarith

theorem d1 (a b) : ∑ u, f u a b * F 1 ![u] = 0 := by
  have h := s.E.bi1 ![a, b]
  rw [s.J2, dext_one s.E.anti] at h; linarith

theorem b3 (a b c e) : -∑ u, (f u a b * F 3 ![u, c, e] - f u a c * F 3 ![u, b, e] + f u a e * F 3 ![u, b, c]
      + f u b c * F 3 ![u, a, e] - f u b e * F 3 ![u, a, c] + f u c e * F 3 ![u, a, b])
    - (H ![a, b, c] * F 1 ![e] - H ![a, b, e] * F 1 ![c] + H ![a, c, e] * F 1 ![b]
      - H ![b, c, e] * F 1 ![a]) = J 4 ![a, b, c, e] := by
  have h := s.E.bi3 ![a, b, c, e]
  rw [dext_three s.E.anti (s.E.altF 3), wedgeA31 s.E.altH] at h; exact h

end Sys55

/-- Rotation in a coordinate plane that does not mix the three blocks. -/
theorem Sys55.gv {I K : Finset (Fin 6)} (s : Sys55 I K f H F J Λ t1 t2) {i j : Fin 6} (hij : i ≠ j)
    (h1 : i ∈ I ↔ j ∈ I) (h2 : i ∈ K ↔ j ∈ K) {c z : ℝ} (h : c ^ 2 + z ^ 2 = 1) :
    Sys55 I K (rotf (QGdS.gv i j c z) f) (rot (QGdS.gv i j c z) H) (fun q => rot (QGdS.gv i j c z) (F q))
      (fun q => rot (QGdS.gv i j c z) (J q)) Λ t1 t2 :=
  s.rotate (orth_gv hij h) (gv_block h1 c z) (gv_block h2 c z)

theorem rot1_gv {i j : Fin 6} (hij : i ≠ j) (c z : ℝ) (A : Ten 6 1) (a) :
    rot (gv i j c z) A ![a] = mx i j c z (fun x => A ![x]) a := by
  have : rot (gv i j c z) A ![a] = ∑ x, gv i j c z a x * A ![x] := by
    unfold rot; simp only [sum_cons (q := 0)]; simp; rfl
  rw [this, sum_gv hij]

/-- a rotation that makes the second of two numbers zero -/
theorem ang0 (p q : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * p + c * q = 0 := by
  by_cases h : p = 0 ∧ q = 0
  · exact ⟨1, 0, by norm_num, by rw [h.1, h.2]; ring⟩
  · have hr : 0 < p ^ 2 + q ^ 2 := by
      by_contra h'; push Not at h'
      refine h ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg p, sq_nonneg q]
    have h0 : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    have h2 : Real.sqrt (p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hr.le
    refine ⟨p / Real.sqrt (p ^ 2 + q ^ 2), q / Real.sqrt (p ^ 2 + q ^ 2), ?_, ?_⟩
    · rw [div_pow, div_pow, h2, ← add_div, div_self hr.ne']
    · field_simp; ring

/-- The system in the frame of the paper with `F₁ = φ e⁵`. -/
structure Fr55 (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q)
    (J : (q : ℕ) → Ten 6 q) (Λ t1 t2 : ℝ) : Prop where
  s : Sys55 {0, 1} {2, 3} f H F J Λ t1 t2
  hL : 0 < Λ
  f5 : F 1 ![5] = 0

namespace Fr55
variable (r : Fr55 f H F J Λ t1 t2)
include r

/-! ## Components -/
theorem an0 (a b) : f a b b = 0 := by linarith [r.s.E.anti a b b]
theorem z (a b c : Fin 6) (h : Odd (legs {0, 1} ![a, b, c]) ∨ Odd (legs {2, 3} ![a, b, c])) : f a b c = 0 :=
  h.elim (r.s.pf a b c) (r.s.pf' a b c)
theorem ans (a b c : Fin 6) (_ : c < b) : f a b c = -f a c b := r.s.E.anti a b c
theorem hz (a b c : Fin 6) (h : Odd (legs {0, 1} ![a, b, c] + 1) ∨ Odd (legs {2, 3} ![a, b, c] + 1)) : H ![a, b, c] = 0 :=
  h.elim (r.s.pH _) (r.s.pH' _)
theorem hs1 (a b c : Fin 6) (_ : b < a) : H ![a, b, c] = -H ![b, a, c] := r.s.E.altH.s3a a b c
theorem hs2 (a b c : Fin 6) (_ : c < b) : H ![a, b, c] = -H ![a, c, b] := r.s.E.altH.s3b a b c
theorem hz1 (a c : Fin 6) : H ![a, a, c] = 0 := r.s.E.altH.eq_zero (i := 0) (j := 1) (by decide) rfl
theorem hz2 (a c : Fin 6) : H ![a, c, c] = 0 := r.s.E.altH.eq_zero (i := 1) (j := 2) (by decide) rfl
theorem wz (a b c : Fin 6) (h : Odd (legs {0, 1} ![a, b, c] + 0) ∨ Odd (legs {2, 3} ![a, b, c] + 0)) : F 3 ![a, b, c] = 0 :=
  h.elim (r.s.p3 _) (r.s.p3' _)
theorem ws1 (a b c : Fin 6) (_ : b < a) : F 3 ![a, b, c] = -F 3 ![b, a, c] := (r.s.E.altF 3).s3a a b c
theorem ws2 (a b c : Fin 6) (_ : c < b) : F 3 ![a, b, c] = -F 3 ![a, c, b] := (r.s.E.altF 3).s3b a b c
theorem wz1 (a c : Fin 6) : F 3 ![a, a, c] = 0 := (r.s.E.altF 3).eq_zero (i := 0) (j := 1) (by decide) rfl
theorem wz2 (a c : Fin 6) : F 3 ![a, c, c] = 0 := (r.s.E.altF 3).eq_zero (i := 1) (j := 2) (by decide) rfl
theorem vz (a : Fin 6) (h : a ≠ 4) : F 1 ![a] = 0 := by
  by_cases h5 : a = 5
  · rw [h5]; exact r.f5
  · have k : ∀ a : Fin 6, a ≠ 4 → a ≠ 5 → Odd (legs {0, 1} ![a] + 1) ∨ Odd (legs {2, 3} ![a] + 1) := by decide
    exact (k a h h5).elim (r.s.p1 _) (r.s.p1' _)
theorem f1sq : F 1 ![4] ^ 2 = 4 * Λ + nsq H + nsq (F 5) := by
  rw [← r.s.traces.2, nsq1, Fin.sum_univ_six, r.vz 0 (by decide), r.vz 1 (by decide), r.vz 2 (by decide), r.vz 3 (by decide),
    r.vz 5 (by decide)]; ring
theorem f14 : F 1 ![4] ≠ 0 := by
  intro h; have := r.f1sq; rw [h] at this
  linarith [nsq_nonneg H, nsq_nonneg (F 5), r.hL]
/-- `dF₁ = 0` -/
theorem z4 (a b) : f 4 a b = 0 := by
  have h := r.s.d1 a b
  rw [Fin.sum_univ_six, r.vz 0 (by decide), r.vz 1 (by decide), r.vz 2 (by decide), r.vz 3 (by decide),
    r.vz 5 (by decide)] at h
  exact (mul_eq_zero.1 (by linarith : f 4 a b * F 1 ![4] = 0)).resolve_right r.f14

/-- rotations in the planes `(e_0, e_1)` and `(e_2, e_3)` -/
theorem gv {i j : Fin 6} (hij : i ≠ j) (h1 : i ∈ ({0, 1} : Finset (Fin 6)) ↔ j ∈ ({0, 1} : Finset (Fin 6)))
    (h2 : i ∈ ({2, 3} : Finset (Fin 6)) ↔ j ∈ ({2, 3} : Finset (Fin 6))) (hi : i ≠ 5) (hj : j ≠ 5) {c z : ℝ}
    (h : c ^ 2 + z ^ 2 = 1) :
    Fr55 (rotf (QGdS.gv i j c z) f) (rot (QGdS.gv i j c z) H) (fun q => rot (QGdS.gv i j c z) (F q))
      (fun q => rot (QGdS.gv i j c z) (J q)) Λ t1 t2 :=
  ⟨r.s.gv hij h1 h2 h, r.hL, by
    show rot (QGdS.gv i j c z) (F 1) ![5] = 0
    rw [rot1_gv hij]; unfold mx; rw [if_neg hi.symm, if_neg hj.symm]; exact r.f5⟩

theorem F5z (x : Fin 6) (hx : x < 4) (v : Fin 5 → Fin 6) (h : ∀ i, v i ≠ x) : F 5 v = 0 := by
  by_contra h0
  have hi := (r.s.E.altF 5).inj h0
  have he : univ.image v = ({x} : Finset (Fin 6))ᶜ := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hy; simpa using h i
    · rw [card_image_of_injective _ hi, card_compl, card_univ, Fintype.card_fin, Fintype.card_fin]; simp
  have hl : ∀ I : Finset (Fin 6), legs I v = ∑ y ∈ ({x} : Finset (Fin 6))ᶜ, if y ∈ I then 0 else 1 := by
    intro I; rw [← he, sum_image (fun a _ b _ hab => hi hab)]; rfl
  have k : ∀ x : Fin 6, x < 4 → Odd ((∑ y ∈ ({x} : Finset (Fin 6))ᶜ, if y ∈ ({0, 1} : Finset (Fin 6)) then 0 else 1) + 1) ∨
      Odd ((∑ y ∈ ({x} : Finset (Fin 6))ᶜ, if y ∈ ({2, 3} : Finset (Fin 6)) then 0 else 1) + 1) := by decide
  rcases k x hx with h' | h'
  · exact h0 (r.s.p5 v (by rw [hl]; exact h'))
  · exact h0 (r.s.p5' v (by rw [hl]; exact h'))
theorem P5 (x : Fin 6) (hx : x < 4) : cip (F 5) (F 5) x x = nsq (F 5) :=
  (nsq_eq_cip (r.s.E.altF 5) x (r.F5z x hx)).symm

/-! ## `p = 0` -/
theorem p_ne (h1 : f 5 0 2 = 0) (h2 : f 5 0 3 = 0) (h3 : f 5 1 2 = 0) (h4 : f 5 1 3 = 0) : False := by
  have tr : ric f 0 0 + ric f 1 1 + ric f 2 2 + ric f 3 3 = 0 := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, h4, mul_zero, zero_mul, add_zero,
      zero_add, neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  rw [r.s.ein 0, r.s.ein 1, r.s.ein 2, r.s.ein 3, r.P5 0 (by decide), r.P5 1 (by decide), r.P5 2 (by decide),
    r.P5 3 (by decide), r.vz 0 (by decide), r.vz 1 (by decide), r.vz 2 (by decide), r.vz 3 (by decide)] at tr
  have k3 := ip_legs r.s.E.altH r.s.E.altH ({0, 1, 2, 3} : Finset (Fin 6)) 1 fun v hv => by
    have hi := r.s.E.altH.inj hv
    have h1 := mt (r.s.pH v) hv; have h1' := mt (r.s.pH' v) hv
    have e : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    have hd : v 0 ≠ v 1 := fun e => absurd (hi e) (by decide)
    have hd' : v 0 ≠ v 2 := fun e => absurd (hi e) (by decide)
    have hd2 : v 1 ≠ v 2 := fun e => absurd (hi e) (by decide)
    rw [e] at h1 h1' ⊢
    revert hd hd' hd2 h1 h1'; generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; clear * -; revert x y z; decide +kernel
  have k4 := ip_legs (r.s.E.altF 3) (r.s.E.altF 3) ({0, 1, 2, 3} : Finset (Fin 6)) 1 fun v hv => by
    have hi := (r.s.E.altF 3).inj hv
    have h1 := mt (r.s.p3 v) hv; have h1' := mt (r.s.p3' v) hv
    have e : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    have hd : v 0 ≠ v 1 := fun e => absurd (hi e) (by decide)
    have hd' : v 0 ≠ v 2 := fun e => absurd (hi e) (by decide)
    have hd2 : v 1 ≠ v 2 := fun e => absurd (hi e) (by decide)
    rw [e] at h1 h1' ⊢
    revert hd hd' hd2 h1 h1'; generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; clear * -; revert x y z; decide +kernel
  rw [show (({0, 1, 2, 3} : Finset (Fin 6))ᶜ) = {4, 5} by decide, sum_pair (by decide)] at k3 k4
  have g3 := sum_cip H; have g4 := sum_cip (F 3)
  rw [Fin.sum_univ_six] at g3 g4
  rw [show ip H H = nsq H from rfl] at k3; rw [show ip (F 3) (F 3) = nsq (F 3) from rfl] at k4
  push_cast at g3 g4 k3 k4
  simp at tr
  obtain ⟨u1, u2⟩ := r.s.traces
  linarith [r.hL]

/-! ## `rank p = 2` -/
theorem rank2 (h1 : f 5 1 2 = 0) (h2 : f 5 0 2 ≠ 0) (h3 : f 5 1 3 ≠ 0) : False := by
  have J := r.s.E.jac
  have e1 : f 2 1 5 = 0 := by
    have := J 2 0 1 2
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 2 1 5 * f 5 0 2 = 0)).resolve_right h2
  have e2 : f 3 1 5 = 0 := by
    have := J 3 0 1 2
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 3 1 5 * f 5 0 2 = 0)).resolve_right h2
  have e3 : f 2 0 5 = 0 := by
    have := J 2 0 1 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, e1, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 2 0 5 * f 5 1 3 = 0)).resolve_right h3
  have e4 : f 3 0 5 = 0 := by
    have := J 3 0 1 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, e2, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 3 0 5 * f 5 1 3 = 0)).resolve_right h3
  have e5 : f 0 2 5 = 0 := by
    have := J 0 1 2 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 0 2 5 * f 5 1 3 = 0)).resolve_right h3
  have e6 : f 1 2 5 = 0 := by
    have := J 1 1 2 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 1 2 5 * f 5 1 3 = 0)).resolve_right h3
  have e7 : f 0 3 5 = 0 := by
    have := J 0 0 2 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, e5, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 0 3 5 * f 5 0 2 = 0)).resolve_right h2
  have e8 : f 1 3 5 = 0 := by
    have := J 1 0 2 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, e6, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 1 3 5 * f 5 0 2 = 0)).resolve_right h2
  have c : ∀ a b, f a 5 b = 0 := by
    intro a b
    rw [r.s.E.anti, neg_eq_zero]
    rcases (show ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by decide) a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by decide) b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | exact r.an0 _ _
      | exact r.z4 _ _
      | exact r.z _ _ _ (by decide)
  have ri : 0 ≤ ric f 5 5 := by
    unfold ric; simp only [c]
    have : 0 ≤ ∑ b, ∑ c, f 5 b c * f 5 b c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
    simp; linarith
  rw [r.s.ein 5, r.f5, if_neg (by decide), if_neg (by decide)] at ri
  obtain ⟨u1, u2⟩ := r.s.traces
  linarith [cip_le r.s.E.altH 5, cip_le (r.s.E.altF 3) 5, cip_le (r.s.E.altF 5) 5, nsq_nonneg H, nsq_nonneg (F 3),
    nsq_nonneg (F 5), r.hL]

end Fr55
end
end QGdS
#print axioms QGdS.Fr55.p_ne
#print axioms QGdS.Fr55.rank2
