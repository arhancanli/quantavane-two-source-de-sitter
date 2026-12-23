import QGdSs6Pol

/-! # Type IIA: the finite checks and the theorem `DatA.isSolution`; from a zero of the Newton argument to a configuration -/

namespace QGdSs6
open Finset QGdS QGdSTo QGdSTw QGdSEx
open QGdSTw.Data (fr fr_alt at2 at3 at3' val0 par_of)
set_option maxHeartbeats 1000000

namespace DatA

/-- All finite checks: parity of the entries under the reflection of the directions transverse to `I1`, and every equation is in the
span of the polynomials in `E`. -/
structure OK (P : DatA) (D : ℤ) (E : List ((ℕ × ℕ) × Mon)) : Prop where
  d0 : D ≠ 0
  ne : P.I1 ≠ P.I2
  u1 : P.I1 ≠ univ
  u2 : P.I2 ≠ univ
  c1 : (P.I1ᶜ).card = 3
  c2 : (P.I2ᶜ).card = 3
  s1 : P.e1 ^ 2 = 1
  s2 : P.e2 ^ 2 = 1
  pf : ∀ a b c, Odd (legs P.I1 ![a, b, c]) → (P.f a b c).1 = 0
  pH : ∀ i, Odd (legs P.I1 (W3 i) + 1) → (P.H (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0
  p2 : ∀ i, Odd (legs P.I1 (W2 i) + 1) → (P.F2 (W2 i 0) (W2 i 1)).1 = 0
  jac : ∀ e i, chk D E (P.rJac e (W3 i 0) (W3 i 1) (W3 i 2)) = true
  un : ∀ b, chk D E (P.rUn b) = true
  L1 : chk D E P.aL1 = true
  L2 : chk D E P.aL2 = true
  ein : ∀ x z, chk D E (P.aE x z) = true
  dH : ∀ i, chk D E (P.rd P.H (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true
  b2 : ∀ i, chk D E (P.aB2 i) = true
  b4 : ∀ i, chk D E (P.aW (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4)) = true
  kb : ∀ i j, chk D E (P.aKB i j) = true
  kc : ∀ i, chk D E (P.aKC i) = true

variable {P : DatA} {D : ℤ} {E : List ((ℕ × ℕ) × Mon)} (K : P.OK D E) {y : ℕ → ℝ} (h0 : y 0 = 1)
  (hE : ∀ e ∈ E, ev y e.2 = 0)
include K h0 hE

omit K h0 hE in
theorem sumT : ∑ I, (P.cfgA y).t I = val y P.t1 + val y P.t2 := by
  have h := P.toData.sum_t y (fun _ => 1)
  simp only [mul_one] at h; exact h

omit K h0 hE in
theorem F2_eq : (P.cfgA y).F2 = nsq (fr y P.f0 0) + nsq (fr y P.c2 2) := by
  unfold Config.F2
  simp only [sum_range_succ, sum_range_zero, P.F_z y (q := 1) (by decide) (by decide),
    P.F_z y (q := 3) (by decide) (by decide), P.F_z y (q := 4) (by decide) (by decide),
    P.F_z y (q := 5) (by decide) (by decide), P.F_z y (q := 6) (by decide) (by decide), nsq_zero, F_0, F_2]
  ring

theorem ein' (x z) : ric (P.cfgA y).f x z = 1 / 2 * cip (P.cfgA y).H (P.cfgA y).H x z
    + 1 / 2 * ∑ m ∈ range 6, cip ((P.cfgA y).F (m + 1)) ((P.cfgA y).F (m + 1)) x z
    + if x = z then 1 / 2 * ∑ I, (if x ∈ I then (P.cfgA y).t I else 0)
      - 1 / 4 * (∑ I, (P.cfgA y).t I + (P.cfgA y).F2) else 0 := by
  have e : ∑ m ∈ range 6, cip ((P.cfgA y).F (m + 1)) ((P.cfgA y).F (m + 1)) x z = cip (fr y P.c2 2) (fr y P.c2 2) x z := by
    refine (sum_eq_single 1 (fun m _ hm => ?_) (fun h => absurd (by decide) h)).trans rfl
    rw [P.F_z y (q := m + 1) (by omega) (by omega)]; exact cip_z _ _ fun _ => rfl
  have S : ∑ I, (if x ∈ I then (P.cfgA y).t I else 0)
      = val y P.t1 * (if x ∈ P.I1 then 1 else 0) + val y P.t2 * (if x ∈ P.I2 then 1 else 0) := by
    rw [← P.toData.sum_t y (fun I => if x ∈ I then 1 else 0)]
    exact sum_congr rfl fun I _ => by split_ifs; exacts [(mul_one _).symm, (mul_zero _).symm]
  have h := chk_sound y K.d0 hE (K.ein x z)
  rw [P.ev_aE y h0] at h
  rw [e, S, sumT, F2_eq, show (P.cfgA y).H = fr y P.cH 3 from rfl]
  by_cases hx : x = z
  · rw [if_pos hx] at h ⊢
    by_cases h1 : x ∈ P.I1 <;> by_cases h2 : x ∈ P.I2 <;> simp only [h1, h2, if_true, if_false] at h ⊢ <;> linarith
  · rw [if_neg hx] at h ⊢; linarith

theorem projF' (I : Finset (Fin 6)) (hI : (P.cfgA y).O I) (q : ℕ) (v : Fin q → Fin 6) (j : ℤ)
    (hq : (q : ℤ) = (Iᶜ).card - 1 - 2 * j) (h : Odd ((legs I v : ℤ) + (Iᶜ).card + j)) : (P.cfgA y).F q v = 0 := by
  have e : I = P.I1 := hI
  subst e
  rw [K.c1] at hq h
  by_cases q0 : q = 0
  · subst q0
    have l0 : legs P.I1 v = 0 := by simp [legs]
    rw [l0, Int.odd_iff] at h; push_cast at hq h; omega
  by_cases q2 : q = 2
  · subst q2
    refine par_of (fr_alt y P.c2 2) P.I1 1 (fun v hv hv' => ?_) v ?_
    · obtain ⟨i, rfl⟩ := al2 v hv; rw [at2']; exact val0 (K.p2 _ hv')
    · rw [Int.odd_iff] at h; rw [Nat.odd_iff]; push_cast at hq h; omega
  rw [P.F_z y q0 q2]; rfl

/-- **Main lemma.** -/
theorem isSolution (ht : val y P.t2 ≤ 0) : (P.cfgA y).IsSolution where
  anti := P.toData.f_anti y
  jac := jac_of (f := (P.toData.cfg y).f) (P.toData.f_anti y) fun e i => by
    rw [← P.toData.ev_jac y]; exact chk_sound y K.d0 hE (K.jac e i)
  unim := fun b => by
    have h := chk_sound y K.d0 hE (K.un b); rw [P.toData.ev_un y h0] at h; exact h
  altH := fr_alt _ _ _
  altF := P.F_alt y
  type := Or.inl fun q hq => P.F_z y (fun h => by subst h; revert hq; decide) (fun h => by subst h; revert hq; decide)
  sign := fun I => by
    show (if I = P.I1 then (P.e1 : ℝ) else if I = P.I2 then (P.e2 : ℝ) else 1) ^ 2 = 1
    split_ifs
    · exact_mod_cast K.s1
    · exact_mod_cast K.s2
    · norm_num
  t9 := by
    show (if univ = P.I1 then val y P.t1 else 0) + (if univ = P.I2 then val y P.t2 else 0) = 0
    rw [if_neg K.u1.symm, if_neg K.u2.symm, add_zero]
  dbrane := fun I hI => by
    have hI' : I ≠ P.I1 := hI
    show (if I = P.I1 then val y P.t1 else 0) + (if I = P.I2 then val y P.t2 else 0) ≤ 0
    rw [if_neg hI']; split_ifs <;> linarith
  projf := fun I hI a b c h => by
    have e : I = P.I1 := hI
    subst e; exact val0 (K.pf a b c h)
  projH := fun I hI v h => by
    have e : I = P.I1 := hI
    subst e
    refine par_of (fr_alt y P.cH 3) P.I1 1 (fun v hv hv' => ?_) v (by rw [Nat.odd_iff]; rw [Nat.even_iff] at h; omega)
    obtain ⟨i, rfl⟩ := al3 v hv; rw [at3']; exact val0 (K.pH _ hv')
  projF := projF' K h0 hE
  L1 := by
    have h := chk_sound y K.d0 hE K.L1
    rw [P.ev_aL1 y h0] at h; rw [sumT, F2_eq]
    show 4 * (1 : ℝ) = _; linarith
  L2 := by
    have h := chk_sound y K.d0 hE K.L2
    rw [P.ev_aL2 y h0] at h
    have T := P.toData.sum_t y (fun I => 6 - ((Iᶜ).card : ℝ))
    rw [show ∑ I : Finset (Fin 6), (6 - ((Iᶜ).card : ℝ)) * (P.cfgA y).t I = _ from
      (sum_congr rfl fun I _ => mul_comm _ _).trans T, K.c1, K.c2]
    simp only [sum_range_succ, sum_range_zero, P.F_z y (q := 1) (by decide) (by decide),
      P.F_z y (q := 3) (by decide) (by decide), P.F_z y (q := 4) (by decide) (by decide),
      P.F_z y (q := 5) (by decide) (by decide), P.F_z y (q := 6) (by decide) (by decide), nsq_zero, F_0, F_2,
      show (P.cfgA y).H = fr y P.cH 3 from rfl]
    push_cast; linarith
  ein := ein' K h0 hE
  bi0 := fun v => (P.toData.src_z y K.ne (by rw [K.c1]; decide) (by rw [K.c2]; decide) v).symm
  bi1 := fun v => by
    rw [P.F_z y (q := 1) (by decide) (by decide), dext_zero_form]
    exact (P.toData.src_z y K.ne (by rw [K.c1]; decide) (by rw [K.c2]; decide) v).symm
  bi2 := ext_list (A := fun v : Fin 3 → Fin 6 => dext (P.toData.cfg y).f (fr y P.c2 2) v
      - (wedge (fr y P.cH 3) (fr y P.f0 0) : Ten 6 (3 + 0)) v) W3 al3
    (alt_sub (QGdSEx.dext_alt _ _) (Torus.wedge_alt (fr y P.cH 3) (fr y P.f0 0))) (P.toData.src_alt y K.ne 3) fun i => by
    have h := chk_sound y K.d0 hE (K.b2 i); rw [P.ev_aB2 y K.ne h0] at h
    show dext (P.toData.cfg y).f (fr y P.c2 2) (W3 i) - (wedge (fr y P.cH 3) (fr y P.f0 0) : Ten 6 (3 + 0)) (W3 i)
      = (P.toData.cfg y).src 3 (W3 i)
    linarith
  bi3 := fun v => by
    rw [P.F_z y (q := 3) (by decide) (by decide), P.F_z y (q := 1) (by decide) (by decide), wedge_zero, dext_zero_form]
    show (0 : ℝ) - 0 = _
    rw [sub_zero]; exact (P.toData.src_z y K.ne (by rw [K.c1]; decide) (by rw [K.c2]; decide) v).symm
  bi4 := fun v => by
    have w : wedge (fr y P.cH 3) (fr y P.c2 2) v = 0 :=
      ext_list (A := wedge (fr y P.cH 3) (fr y P.c2 2)) (B := (0 : Ten 6 5)) W5 al5 (Torus.wedge_alt _ _) (fun _ _ => by simp)
        (fun i => by
          have h := chk_sound y K.d0 hE (K.b4 i); rw [P.ev_aW y] at h
          exact (congrArg _ (Data.idx5 i)).trans h) v
    rw [P.F_z y (q := 4) (by decide) (by decide), dext_zero_form]
    show (0 : ℝ) - wedge (fr y P.cH 3) (fr y P.c2 2) v = _
    rw [w, sub_zero]; exact (P.toData.src_z y K.ne (by rw [K.c1]; decide) (by rw [K.c2]; decide) v).symm
  bi5 := fun v => by
    rw [P.F_z y (q := 5) (by decide) (by decide), P.F_z y (q := 3) (by decide) (by decide), wedge_zero, dext_zero_form]
    show (0 : ℝ) - 0 = _
    rw [sub_zero]; exact (P.toData.src_z y K.ne (by rw [K.c1]; decide) (by rw [K.c2]; decide) v).symm
  dH := ext_list (B := (0 : Ten 6 4)) W4 al4 (QGdSEx.dext_alt _ _) (fun _ _ => by simp) fun i => by
    have h := chk_sound y K.d0 hE (K.dH i)
    rw [show P.rd P.H = P.rd (E3 P.cH) from rfl, P.toData.ev_rd y] at h
    exact (congrArg _ (Data.idx4 i)).trans h
  fluxB := fun B hB => by
    refine Eq.trans (congrArg₂ (· + ·) rfl (sum_eq_single 0 (fun q _ hq => ?_) (fun h => absurd (by decide) h)))
      (fluxB_A (f := (P.toData.cfg y).f) (F0 := fr y P.f0 0) (fr_alt y P.cH 3) (fr_alt y P.c2 2) (fun i j => ?_) hB)
    · by_cases q2 : q = 2
      · subst q2; rw [P.F_z y (q := 2 + 2) (by decide) (by decide), ip_zero_right]
      · rw [P.F_z y hq q2, wedge_zero, ip_zero_left]
    · have h := chk_sound y K.d0 hE (K.kb i j); rw [P.ev_aKB y] at h; linarith
  fluxC0 := by rw [P.F_z y (q := 3) (by decide) (by decide), ip_zero_right]
  fluxC := fun m C hC => by
    rw [P.F_z y (q := 3 + (m + 1)) (by omega) (by omega), ip_zero_right, sub_zero]
    by_cases h1 : m = 0
    · subst h1
      exact fluxC0_A (f := (P.toData.cfg y).f) (fr_alt y P.c2 2)
        (fun i => by have h := chk_sound y K.d0 hE (K.kc i); rw [P.ev_aKC y] at h; exact h) C
    · rw [P.F_z y (q := 2 + m) (by omega) (by omega), ip_zero_right]

omit h0 hE in
/-- **From a zero to a solution**; the unknowns of the tables are those of the Newton argument divided by the scale. -/
theorem OK.exists_point {n : ℕ} (hn : P.t1 = (1, n + 1) ∧ P.t2 = (1, n + 2)) (Y : Fin n → ℝ) (X : ℤ) (hX : X ≠ 0)
    (c C : Fin n → ℤ) (hC : ∀ j, C j = c j * X ^ 2) {L : Fin n → Quad n} (h : ∀ j, (C j : ℝ) + qf (L j) Y = 0) {T1 T2 : Quad n}
    {S : List (ℤ × List ℤ)} (hS : chkS (rawL L c T1 T2) S E = true) (h6 : qf T2 Y < 0) :
    ∃ y : ℕ → ℝ, (∀ i : Fin n, y (i.val + 1) = Y i / X) ∧ (P.cfgA y).IsSolution ∧ (P.cfgA y).Λ = 1 ∧
      0 < (P.cfgA y).t P.I1 ∧ (P.cfgA y).t P.I2 < 0 ∧ (∀ I, I ≠ P.I1 → I ≠ P.I2 → (P.cfgA y).t I = 0) ∧
      (∀ I, (P.cfgA y).O I ↔ I = P.I1) := by
  have hX' : (X : ℝ) ≠ 0 := by exact_mod_cast hX
  have hX2 : 0 < (X : ℝ) ^ 2 := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = pt Y (X : ℝ) (qf T1 Y / (X : ℝ) ^ 2) (qf T2 Y / (X : ℝ) ^ 2) := ⟨_, rfl⟩
  have h0 : y 0 = 1 := by rw [hy]; rfl
  have y1 : y (n + 1) = qf T1 Y / (X : ℝ) ^ 2 := by
    rw [hy]; unfold pt; rw [if_neg (by omega), dif_neg (by omega), if_pos rfl]
  have y2 : y (n + 2) = qf T2 Y / (X : ℝ) ^ 2 := by
    rw [hy]; unfold pt; rw [if_neg (by omega), dif_neg (by omega), if_neg (by omega)]
  have hL : ∀ L : Quad n, ev y (liftQ L) = qf L Y / (X : ℝ) ^ 2 := fun L => by rw [hy, ev_lift]
  have hR : ∀ r ∈ rawL L c T1 T2, ev y r = 0 := by
    intro r hr
    unfold rawL at hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
      rw [ev_cons, hL]
      show (c j : ℝ) * y 0 * y 0 + _ = 0
      have := h j; rw [hC j] at this; push_cast at this
      rw [h0]; field_simp; linarith
    · rcases List.mem_cons.1 hr with rfl | hr
      · rw [ev_cons, hL]; show ((-1 : ℤ) : ℝ) * y 0 * y (n + 1) + _ = 0
        rw [h0, y1]; push_cast; ring
      · rw [List.mem_singleton.1 hr, ev_cons, hL]; show ((-1 : ℤ) : ℝ) * y 0 * y (n + 2) + _ = 0
        rw [h0, y2]; push_cast; ring
  have hE := chkS_sound hR S E hS
  have v1 : val y P.t1 = y (n + 1) := by rw [hn.1]; simp [QGdSTw.val]
  have v2 : val y P.t2 = y (n + 2) := by rw [hn.2]; simp [QGdSTw.val]
  have t2 : val y P.t2 < 0 := by rw [v2, y2]; exact div_neg_of_neg_of_pos h6 hX2
  have sol := isSolution K h0 hE t2.le
  have e1 : (P.cfgA y).t P.I1 = val y P.t1 := by
    show (if P.I1 = P.I1 then val y P.t1 else 0) + (if P.I1 = P.I2 then val y P.t2 else 0) = _
    rw [if_pos rfl, if_neg K.ne, add_zero]
  have e2 : (P.cfgA y).t P.I2 = val y P.t2 := by
    show (if P.I2 = P.I1 then val y P.t1 else 0) + (if P.I2 = P.I2 then val y P.t2 else 0) = _
    rw [if_pos rfl, if_neg K.ne.symm, zero_add]
  refine ⟨y, fun i => by rw [hy, pt_succ], sol, rfl, ?_, by rw [e2]; exact t2, ?_, fun I => Iff.rfl⟩
  · have l := sol.L1
    rw [sumT] at l
    have l' : 4 * (1 : ℝ) = val y P.t1 + val y P.t2 - (P.cfgA y).F2 := l
    have hF : 0 ≤ (P.cfgA y).F2 := sum_nonneg fun q _ => nsq_nonneg _
    rw [e1]; linarith
  · intro I h1 h2
    show (if I = P.I1 then val y P.t1 else 0) + (if I = P.I2 then val y P.t2 else 0) = 0
    rw [if_neg h1, if_neg h2, add_zero]

end DatA
end QGdSs6
#print axioms QGdSs6.DatA.isSolution
#print axioms QGdSs6.DatA.OK.exists_point
