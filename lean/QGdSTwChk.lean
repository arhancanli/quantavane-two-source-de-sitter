import QGdSTwSol

/-! # The finite checks and the theorem: `Data.isSolution` -/

namespace QGdSTw
open Finset QGdS QGdSTo
set_option maxHeartbeats 1000000

namespace Data

/-- All finite checks: parity of the entries under the reflection of the directions transverse to `I1`, and every equation is in the
span of the polynomials in `E`. -/
structure OK (P : Data) (D : ℤ) (E : List ((ℕ × ℕ) × Mon)) : Prop where
  d0 : D ≠ 0
  ne : P.I1 ≠ P.I2
  u1 : P.I1 ≠ univ
  u2 : P.I2 ≠ univ
  c1 : (P.I1ᶜ).card = 4
  c2 : (P.I2ᶜ).card = 2 ∨ (P.I2ᶜ).card = 4
  w2 : P.w2 = 6 - ((P.I2ᶜ).card : ℤ)
  s1 : P.e1 ^ 2 = 1
  s2 : P.e2 ^ 2 = 1
  pf : ∀ a b c, Odd (legs P.I1 ![a, b, c]) → (P.f a b c).1 = 0
  pH : ∀ i, Odd (legs P.I1 (W3 i) + 1) → (P.H (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0
  p1 : ∀ a, Odd (legs P.I1 ![a] + 1) → (P.F1 a).1 = 0
  p3 : ∀ i, Odd (legs P.I1 (W3 i) + 0) → (P.F3 (W3 i 0) (W3 i 1) (W3 i 2)).1 = 0
  p5 : ∀ i, Odd (legs P.I1 (W5 i) + 1) → (P.F5 (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4)).1 = 0
  jac : ∀ e i, chk D E (P.rJac e (W3 i 0) (W3 i 1) (W3 i 2)) = true
  un : ∀ b, chk D E (P.rUn b) = true
  L1 : chk D E P.rL1 = true
  L2 : chk D E P.rL2 = true
  ein : ∀ x z, chk D E (P.rEin x z) = true
  dH : ∀ i, chk D E (P.rd P.H (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true
  b1 : ∀ i, chk D E (P.rB1 i) = true
  b3 : ∀ i, chk D E (P.rB3 i) = true
  b5 : chk D E P.rB5 = true
  kb : ∀ i j, chk D E (P.rKB i j) = true
  k1 : ∀ i j, chk D E (P.rK1 i j) = true
  k3 : ∀ i, chk D E (P.rK3 (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) = true
  c0 : chk D E P.rC0 = true

/-- Parity needs to be checked for ordered indices only. -/
theorem par_of {q : ℕ} {A : Ten 6 q} (hA : Alt A) (I : Finset (Fin 6)) (s : ℕ)
    (h : ∀ v, StrictMono v → Odd (legs I v + s) → A v = 0) (v) (hv : Odd (legs I v + s)) : A v = 0 := by
  have k := QGdSEx.ext_sorted (A := fun v => if Odd (legs I v + s) then A v else 0) (B := (0 : Ten 6 q)) (fun v σ => by
    show (if Odd (legs I (v ∘ σ) + s) then A (v ∘ σ) else 0) = sg σ * (if Odd (legs I v + s) then A v else 0)
    rw [legs_comp, hA]; split_ifs <;> simp) (fun _ _ => by simp) (fun v hv => by
    show (if Odd (legs I v + s) then A v else 0) = 0
    split_ifs with h'
    · exact h v hv h'
    · rfl) v
  have k' : (if Odd (legs I v + s) then A v else 0) = 0 := k
  rwa [if_pos hv] at k'

theorem val0 {y : ℕ → ℝ} {e : Ent} (h : e.1 = 0) : val y e = 0 := by unfold val; rw [h]; simp

theorem al6 (v : Fin 6 → Fin 6) (hv : StrictMono v) : v = ![0, 1, 2, 3, 4, 5] := by
  have hc : ((∅ : Finset (Fin 6))ᶜ).card = 6 := by simp
  have hw : StrictMono (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) := by
    rw [Fin.strictMono_iff_lt_succ]; decide
  exact (QGdSEx.emb_eq hc v (fun i => by simp) hv).symm.trans (QGdSEx.emb_eq hc _ (fun i => by simp) hw)

variable {P : Data} {D : ℤ} {E : List ((ℕ × ℕ) × Mon)} (K : P.OK D E) {y : ℕ → ℝ} (h0 : y 0 = 1)
  (hE : ∀ e ∈ E, ev y e.2 = 0)
include K h0 hE

theorem sumT : ∑ I, (P.cfg y).t I = val y P.t1 + val y P.t2 := by
  have := P.sum_t y (fun _ => 1); simpa using this

theorem F2_eq : (P.cfg y).F2 = nsq (fr y P.c1 1) + nsq (fr y P.c3 3) + nsq (fr y P.c5 5) := by
  unfold Config.F2
  simp only [sum_range_succ, sum_range_zero, P.F_z y (q := 0) (by decide) (by decide) (by decide),
    P.F_z y (q := 2) (by decide) (by decide) (by decide), P.F_z y (q := 4) (by decide) (by decide) (by decide),
    P.F_z y (q := 6) (by decide) (by decide) (by decide), nsq_zero, F_1, F_3, F_5]
  ring

theorem ein' (x z) : ric (P.cfg y).f x z = 1 / 2 * cip (P.cfg y).H (P.cfg y).H x z
    + 1 / 2 * ∑ m ∈ range 6, cip ((P.cfg y).F (m + 1)) ((P.cfg y).F (m + 1)) x z
    + if x = z then 1 / 2 * ∑ I, (if x ∈ I then (P.cfg y).t I else 0)
      - 1 / 4 * (∑ I, (P.cfg y).t I + (P.cfg y).F2) else 0 := by
  have e : ∑ m ∈ range 6, cip ((P.cfg y).F (m + 1)) ((P.cfg y).F (m + 1)) x z = cip (fr y P.c1 1) (fr y P.c1 1) x z
      + cip (fr y P.c3 3) (fr y P.c3 3) x z + cip (fr y P.c5 5) (fr y P.c5 5) x z := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    have a2 : cip ((P.cfg y).F (1 + 1)) ((P.cfg y).F (1 + 1)) x z = 0 := cip_z _ _ fun u => by
      rw [show (P.cfg y).F (1 + 1) = 0 from P.F_z y (q := 2) (by decide) (by decide) (by decide)]; rfl
    have a4 : cip ((P.cfg y).F (3 + 1)) ((P.cfg y).F (3 + 1)) x z = 0 := cip_z _ _ fun u => by
      rw [show (P.cfg y).F (3 + 1) = 0 from P.F_z y (q := 4) (by decide) (by decide) (by decide)]; rfl
    have a6 : cip ((P.cfg y).F (5 + 1)) ((P.cfg y).F (5 + 1)) x z = 0 := cip_z _ _ fun u => by
      rw [show (P.cfg y).F (5 + 1) = 0 from P.F_z y (q := 6) (by decide) (by decide) (by decide)]; rfl
    rw [a2, a4, a6]
    show 0 + cip (fr y P.c1 1) (fr y P.c1 1) x z + 0 + cip (fr y P.c3 3) (fr y P.c3 3) x z + 0
      + cip (fr y P.c5 5) (fr y P.c5 5) x z + 0 = _
    ring
  have S : ∑ I, (if x ∈ I then (P.cfg y).t I else 0)
      = val y P.t1 * (if x ∈ P.I1 then 1 else 0) + val y P.t2 * (if x ∈ P.I2 then 1 else 0) := by
    rw [← P.sum_t y (fun I => if x ∈ I then 1 else 0)]
    exact sum_congr rfl fun I _ => by split_ifs <;> simp
  have h := chk_sound y K.d0 hE (K.ein x z)
  rw [P.ev_Ein y h0] at h
  rw [e, S, sumT K h0 hE, F2_eq K h0 hE, cfg_H]
  by_cases hx : x = z
  · rw [if_pos hx] at h ⊢
    by_cases h1 : x ∈ P.I1 <;> by_cases h2 : x ∈ P.I2 <;> simp only [h1, h2, if_true, if_false] at h ⊢ <;> linarith
  · rw [if_neg hx] at h ⊢; linarith

theorem projF' (I : Finset (Fin 6)) (hI : (P.cfg y).O I) (q : ℕ) (v : Fin q → Fin 6) (j : ℤ)
    (hq : (q : ℤ) = (Iᶜ).card - 1 - 2 * j) (h : Odd ((legs I v : ℤ) + (Iᶜ).card + j)) : (P.cfg y).F q v = 0 := by
  have e : I = P.I1 := hI
  subst e
  rw [K.c1] at hq h
  by_cases q1 : q = 1
  · subst q1
    refine par_of (fr_alt y P.c1 1) P.I1 1 (fun v _ hv => ?_) v ?_
    · have ev : v = ![v 0] := by funext i; fin_cases i; rfl
      rw [ev] at hv ⊢; rw [at1]; exact val0 (K.p1 _ hv)
    · rw [Int.odd_iff] at h; rw [Nat.odd_iff]; push_cast at hq h; omega
  by_cases q3 : q = 3
  · subst q3
    refine par_of (fr_alt y P.c3 3) P.I1 0 (fun v hv hv' => ?_) v ?_
    · obtain ⟨i, rfl⟩ := al3 v hv; rw [at3']; exact val0 (K.p3 _ hv')
    · rw [Int.odd_iff] at h; rw [Nat.odd_iff]; push_cast at hq h; omega
  by_cases q5 : q = 5
  · subst q5
    refine par_of (fr_alt y P.c5 5) P.I1 1 (fun v hv hv' => ?_) v ?_
    · obtain ⟨i, rfl⟩ := al5 v hv; rw [at5']; exact val0 (K.p5 _ hv')
    · rw [Int.odd_iff] at h; rw [Nat.odd_iff]; push_cast at hq h; omega
  rw [P.F_z y q1 q3 q5]; rfl

/-- **Main lemma.** -/
theorem isSolution (ht : val y P.t2 ≤ 0) : (P.cfg y).IsSolution where
  anti := P.f_anti y
  jac := jac_of (P.f_anti y) fun e i => by
    rw [← P.ev_jac y]; exact chk_sound y K.d0 hE (K.jac e i)
  unim := fun b => by rw [← P.ev_un y h0]; exact chk_sound y K.d0 hE (K.un b)
  altH := fr_alt _ _ _
  altF := P.F_alt y
  type := Or.inr fun q hq => P.F_z y (fun h => by subst h; revert hq; decide) (fun h => by subst h; revert hq; decide)
    (fun h => by subst h; revert hq; decide)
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
    rw [P.ev_L1 y h0] at h; rw [sumT K h0 hE, F2_eq K h0 hE]
    show 4 * (1 : ℝ) = _; linarith
  L2 := by
    have h := chk_sound y K.d0 hE K.L2
    rw [P.ev_L2 y h0] at h
    have T := P.sum_t y (fun I => 6 - ((Iᶜ).card : ℝ))
    have w : (P.w2 : ℝ) = 6 - ((P.I2ᶜ).card : ℝ) := by rw [K.w2]; push_cast; ring
    rw [show ∑ I : Finset (Fin 6), (6 - ((Iᶜ).card : ℝ)) * (P.cfg y).t I = _ from
      (sum_congr rfl fun I _ => mul_comm _ _).trans T, K.c1, ← w]
    simp only [sum_range_succ, sum_range_zero, P.F_z y (q := 0) (by decide) (by decide) (by decide),
      P.F_z y (q := 2) (by decide) (by decide) (by decide), P.F_z y (q := 4) (by decide) (by decide) (by decide),
      P.F_z y (q := 6) (by decide) (by decide) (by decide), nsq_zero, F_1, F_3, F_5, cfg_H]
    push_cast; linarith
  ein := ein' K h0 hE
  bi0 := fun v => (P.src_z y K.ne (by rw [K.c1]; decide) (by rcases K.c2 with h | h <;> rw [h] <;> decide) v).symm
  bi1 := ext_list W2 al2 (QGdSEx.dext_alt _ _) (P.src_alt y K.ne 2) fun i => by
    have h := chk_sound y K.d0 hE (K.b1 i); rw [P.ev_B1 y K.ne h0] at h; rw [F_1]; linarith
  bi2 := fun v => by
    rw [P.src_z y K.ne (k := 3) (by rw [K.c1]; decide) (by rcases K.c2 with h | h <;> rw [h] <;> decide),
      P.F_z y (q := 2) (by decide) (by decide) (by decide), P.F_z y (q := 0) (by decide) (by decide) (by decide),
      wedge_zero, dext_zero_form]; simp
  bi3 := ext_list (A := fun v => dext (P.cfg y).f (fr y P.c3 3) v - wedge (fr y P.cH 3) (fr y P.c1 1) v) W4 al4
    (alt_sub (QGdSEx.dext_alt _ _) (Torus.wedge_alt _ _)) (P.src_alt y K.ne 4) fun i => by
    have h := chk_sound y K.d0 hE (K.b3 i); rw [P.ev_B3 y K.ne h0] at h
    show dext (P.cfg y).f (fr y P.c3 3) (W4 i) - wedge (fr y P.cH 3) (fr y P.c1 1) (W4 i) = _
    linarith
  bi4 := fun v => by
    rw [P.src_z y K.ne (k := 5) (by rw [K.c1]; decide) (by rcases K.c2 with h | h <;> rw [h] <;> decide),
      P.F_z y (q := 4) (by decide) (by decide) (by decide), P.F_z y (q := 2) (by decide) (by decide) (by decide),
      wedge_zero, dext_zero_form]; simp
  bi5 := fun v => by
    rw [P.src_z y K.ne (k := 6) (by rw [K.c1]; decide) (by rcases K.c2 with h | h <;> rw [h] <;> decide)]
    refine QGdSEx.ext_sorted (A := fun v => dext (P.cfg y).f (fr y P.c5 5) v - wedge (fr y P.cH 3) (fr y P.c3 3) v)
      (B := (0 : Ten 6 6)) (alt_sub (QGdSEx.dext_alt _ _) (Torus.wedge_alt _ _)) (fun _ _ => by simp) (fun v hv => ?_) v
    rw [al6 v hv]
    have h := chk_sound y K.d0 hE K.b5; rw [P.ev_B5 y] at h; exact h
  dH := ext_list (B := (0 : Ten 6 4)) W4 al4 (QGdSEx.dext_alt _ _) (fun _ _ => by simp) fun i => by
    have h := chk_sound y K.d0 hE (K.dH i)
    rw [show P.rd P.H = P.rd (E3 P.cH) from rfl, P.ev_rd y] at h
    exact (congrArg _ (idx4 i)).trans h
  fluxB := fun B hB => by
    have h := fluxB_of (f := (P.cfg y).f) (F1 := fr y P.c1 1) (fr_alt y P.cH 3) (fr_alt y P.c3 3) (fr_alt y P.c5 5)
      (fun i j => by have h := chk_sound y K.d0 hE (K.kb i j); rw [P.ev_KB y] at h; linarith) hB
    simp only [sum_range_succ, sum_range_zero, P.F_z y (q := 0) (by decide) (by decide) (by decide),
      P.F_z y (q := 2) (by decide) (by decide) (by decide), P.F_z y (q := 4) (by decide) (by decide) (by decide),
      wedge_zero, ip_zero_left, add_zero, zero_add]
    exact h
  fluxC0 := by rw [cfg_H, F_3, ← P.ev_C0 y]; exact chk_sound y K.d0 hE K.c0
  fluxC := fun m C hC => by
    by_cases h1 : m = 1
    · subst h1
      exact fluxC1_of (f := (P.cfg y).f) (H := fr y P.cH 3) (fr_alt y P.c3 3) (fr_alt y P.c5 5)
        (fun i j => by have h := chk_sound y K.d0 hE (K.k1 i j); rw [P.ev_K1 y] at h; linarith) hC
    rw [P.F_z y (q := 3 + (m + 1)) (by omega) (by omega) (by omega), ip_zero_right, sub_zero]
    by_cases h3 : m = 3
    · subst h3
      exact fluxC3_of (f := (P.cfg y).f) (fr_alt y P.c5 5)
        (fun i => by have h := chk_sound y K.d0 hE (K.k3 i); rw [P.ev_K3 y] at h; exact h) hC
    · by_cases h1' : m = 1
      · exact absurd h1' h1
      rw [P.F_z y (q := 2 + m) (by omega) (by omega) (by omega), ip_zero_right]

end Data
end QGdSTw
#print axioms QGdSTw.Data.isSolution
