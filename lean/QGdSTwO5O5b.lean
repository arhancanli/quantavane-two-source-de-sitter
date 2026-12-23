import QGdSTwO5O5

/-! # Theorem 4 (class s55): the case `rank p = 1`, the frame, and the theorem -/

namespace QGdS
open Finset
set_option maxHeartbeats 2000000

section
variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t1 t2 : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem legsH : ∀ a b c : Fin 6, (¬ Odd (legs {0, 1} ![a, b, c] + 1) ∧ ¬ Odd (legs {2, 3} ![a, b, c] + 1) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    legs {0, 1, 2, 3} ![a, b, c] = 1 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem legsW : ∀ a b c : Fin 6, (¬ Odd (legs {0, 1} ![a, b, c] + 0) ∧ ¬ Odd (legs {2, 3} ![a, b, c] + 0) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    legs {0, 1, 2, 3} ![a, b, c] = 1 := by decide +kernel

namespace Fr55
variable (r : Fr55 f H F J Λ t1 t2)
include r

theorem n3 {A : Ten 6 3} (hA : Alt A) (h : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → A ![a, b, c] ≠ 0 →
    legs {0, 1, 2, 3} ![a, b, c] = 1) : nsq A = cip A A 4 4 + cip A A 5 5 := by
  have k3 := ip_legs hA hA ({0, 1, 2, 3} : Finset (Fin 6)) 1 fun v hv => by
    have hi := hA.inj hv
    have e : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [e] at hv ⊢
    exact h _ _ _ (fun e => absurd (hi e) (by decide)) (fun e => absurd (hi e) (by decide)) (fun e => absurd (hi e) (by decide)) hv
  rw [show (({0, 1, 2, 3} : Finset (Fin 6))ᶜ) = {4, 5} by decide, sum_pair (by decide)] at k3
  rw [k3]; unfold nsq; push_cast; ring

theorem Hc : nsq H = H ![0, 1, 4] ^ 2 + H ![0, 1, 5] ^ 2 + H ![2, 3, 4] ^ 2 + H ![2, 3, 5] ^ 2 ∧
    cip H H 1 1 = H ![0, 1, 4] ^ 2 + H ![0, 1, 5] ^ 2 ∧ cip H H 3 3 = H ![2, 3, 4] ^ 2 + H ![2, 3, 5] ^ 2 := by
  have k := r.n3 r.s.E.altH fun a b c hab hac hbc hv => by
    have h1 := mt (r.s.pH _) hv; have h1' := mt (r.s.pH' _) hv
    exact legsH _ _ _ ⟨h1, h1', hab, hac, hbc⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [k, cip3, cip3]
    simp (disch := decide) only [Fin.sum_univ_six, r.hz1, r.hz2, r.hz, r.hs1, r.hs2, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  all_goals
    rw [cip3]
    simp (disch := decide) only [Fin.sum_univ_six, r.hz1, r.hz2, r.hz, r.hs1, r.hs2, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg]
    ring

theorem Wc (w : F 3 ![1, 3, 5] = 0) : nsq (F 3) = F 3 ![0, 2, 4] ^ 2 + F 3 ![0, 3, 4] ^ 2 + F 3 ![1, 2, 4] ^ 2 + F 3 ![1, 3, 4] ^ 2
      + F 3 ![0, 2, 5] ^ 2 + F 3 ![0, 3, 5] ^ 2 + F 3 ![1, 2, 5] ^ 2 ∧
    cip (F 3) (F 3) 1 1 = F 3 ![1, 2, 4] ^ 2 + F 3 ![1, 2, 5] ^ 2 + F 3 ![1, 3, 4] ^ 2 ∧
    cip (F 3) (F 3) 3 3 = F 3 ![0, 3, 4] ^ 2 + F 3 ![0, 3, 5] ^ 2 + F 3 ![1, 3, 4] ^ 2 := by
  have k := r.n3 (r.s.E.altF 3) fun a b c hab hac hbc hv => by
    have h1 := mt (r.s.p3 _) hv; have h1' := mt (r.s.p3' _) hv
    exact legsW _ _ _ ⟨h1, h1', hab, hac, hbc⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [k, cip3, cip3]
    simp (disch := decide) only [Fin.sum_univ_six, r.wz1, r.wz2, r.wz, r.ws1, r.ws2, w, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  all_goals
    rw [cip3]
    simp (disch := decide) only [Fin.sum_univ_six, r.wz1, r.wz2, r.wz, r.ws1, r.ws2, w, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg]
    ring

theorem Vc : nsq (F 5) = F 5 ![0, 1, 2, 3, 4] ^ 2 + F 5 ![0, 1, 2, 3, 5] ^ 2 := by
  have e : nsq (F 5) = ∑ i, F 5 (QGdSTo.W5 i) * F 5 (QGdSTo.W5 i) := QGdSTw.ip5s (r.s.E.altF 5) (r.s.E.altF 5)
  rw [e, Fin.sum_univ_six]
  show F 5 ![0, 1, 2, 3, 4] * F 5 ![0, 1, 2, 3, 4] + F 5 ![0, 1, 2, 3, 5] * F 5 ![0, 1, 2, 3, 5]
    + F 5 ![0, 1, 2, 4, 5] * F 5 ![0, 1, 2, 4, 5] + F 5 ![0, 1, 3, 4, 5] * F 5 ![0, 1, 3, 4, 5]
    + F 5 ![0, 2, 3, 4, 5] * F 5 ![0, 2, 3, 4, 5] + F 5 ![1, 2, 3, 4, 5] * F 5 ![1, 2, 3, 4, 5] = _
  rw [r.F5z 3 (by decide) ![0, 1, 2, 4, 5] (by decide), r.F5z 2 (by decide) ![0, 1, 3, 4, 5] (by decide),
    r.F5z 1 (by decide) ![0, 2, 3, 4, 5] (by decide), r.F5z 0 (by decide) ![1, 2, 3, 4, 5] (by decide)]
  ring

/-- `⟨F₃, ι ι F₅⟩` for the directions `e_1, e_3` -/
theorem W5c : ip (F 3) (i2 (F 5) 1 3) = -(F 3 ![0, 2, 4] * F 5 ![0, 1, 2, 3, 4] + F 3 ![0, 2, 5] * F 5 ![0, 1, 2, 3, 5]) ∧
    ip (F 3) (i2 (F 5) 3 1) = F 3 ![0, 2, 4] * F 5 ![0, 1, 2, 3, 4] + F 3 ![0, 2, 5] * F 5 ![0, 1, 2, 3, 5] := by
  have a5 := r.s.E.altF 5
  have e4 : ∀ x : Fin 6, F 5 ![1, 3, 0, 2, x] = -F 5 ![0, 1, 2, 3, x] := fun x => by
    rw [s5b a5 1 3 0 2 x, s5a a5 1 0 3 2 x, s5c a5 0 1 3 2 x, neg_neg]
  have e1 : ip (F 3) (i2 (F 5) 1 3) = -(F 3 ![0, 2, 4] * F 5 ![0, 1, 2, 3, 4] + F 3 ![0, 2, 5] * F 5 ![0, 1, 2, 3, 5]) := by
    have e := QGdSTo.ip3s (r.s.E.altF 3) (alt_i2 (m := 3) a5 1 3)
    rw [e]
    have k : ∀ a b c : Fin 6, i2 (F 5) 1 3 ![a, b, c] = F 5 ![1, 3, a, b, c] := fun a b c => by
      refine congrArg (F 5) (funext fun i => ?_); fin_cases i <;> rfl
    have z : ∀ i : Fin 20, i ≠ 5 → i ≠ 6 → F 3 (QGdSTo.W3 i) * i2 (F 5) 1 3 (QGdSTo.W3 i) = 0 := by
      intro i h5 h6
      have w : QGdSTo.W3 i = ![QGdSTo.W3 i 0, QGdSTo.W3 i 1, QGdSTo.W3 i 2] := by funext l; fin_cases l <;> rfl
      have d : ∀ i : Fin 20, i ≠ 5 → i ≠ 6 → (Odd (legs {0, 1} ![QGdSTo.W3 i 0, QGdSTo.W3 i 1, QGdSTo.W3 i 2] + 0) ∨
          Odd (legs {2, 3} ![QGdSTo.W3 i 0, QGdSTo.W3 i 1, QGdSTo.W3 i 2] + 0)) ∨
          ¬ Function.Injective ![1, 3, QGdSTo.W3 i 0, QGdSTo.W3 i 1, QGdSTo.W3 i 2] := by decide +kernel
      rw [w, k]
      rcases d i h5 h6 with h | h
      · rw [r.wz _ _ _ h, zero_mul]
      · have : F 5 ![1, 3, QGdSTo.W3 i 0, QGdSTo.W3 i 1, QGdSTo.W3 i 2] = 0 := by by_contra h0; exact h (a5.inj h0)
        rw [this, mul_zero]
    rw [← sum_subset (subset_univ ({5, 6} : Finset (Fin 20))) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact z i hi.1 hi.2, sum_pair (by decide)]
    show F 3 ![0, 2, 4] * i2 (F 5) 1 3 ![0, 2, 4] + F 3 ![0, 2, 5] * i2 (F 5) 1 3 ![0, 2, 5] = _
    rw [k, k, e4, e4]; ring
  refine ⟨e1, ?_⟩
  rw [i2_swap (m := 3) a5 3 1, ip_smul_r, e1]; ring

/-! ## `rank p = 1` -/
theorem rank1 (h0 : f 5 0 2 ≠ 0) (h1 : f 5 0 3 = 0) (h2 : f 5 1 2 = 0) (h3 : f 5 1 3 = 0) : False := by
  have J := r.s.E.jac
  have e1 : f 0 3 5 = 0 := by
    have := J 0 0 2 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 0 3 5 * f 5 0 2 = 0)).resolve_right h0
  have e2 : f 1 3 5 = 0 := by
    have := J 1 0 2 3
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 1 3 5 * f 5 0 2 = 0)).resolve_right h0
  have e3 : f 2 1 5 = 0 := by
    have := J 2 0 1 2
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 2 1 5 * f 5 0 2 = 0)).resolve_right h0
  have e4 : f 3 1 5 = 0 := by
    have := J 3 0 1 2
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 3 1 5 * f 5 0 2 = 0)).resolve_right h0
  have e5 : f 2 1 4 = 0 := by
    have := J 5 0 1 4
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 2 1 4 * f 5 0 2 = 0)).resolve_right h0
  have e6 : f 0 3 4 = 0 := by
    have := J 5 2 3 4
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : f 0 3 4 * f 5 0 2 = 0)).resolve_right h0
  have w : F 3 ![1, 3, 5] = 0 := by
    have := r.s.b3 0 1 2 3
    rw [r.s.J4 ![0, 1, 2, 3] ⟨0, by decide⟩ ⟨2, by decide⟩, r.vz 0 (by decide), r.vz 1 (by decide), r.vz 2 (by decide),
      r.vz 3 (by decide)] at this
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, r.wz1, r.wz2, r.wz, r.ws1, r.ws2,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_neg, neg_mul, neg_neg] at this
    exact (mul_eq_zero.1 (by linarith : F 3 ![1, 3, 5] * f 5 0 2 = 0)).resolve_right h0
  obtain ⟨H1, H2, H3⟩ := r.Hc
  obtain ⟨W1, W2, W3⟩ := r.Wc w
  have V := r.Vc
  have hp := r.f1sq
  obtain ⟨u1, u2⟩ := r.s.traces
  -- the Einstein equations along `e_1` and `e_3`
  have em : F 3 ![1, 3, 4] ^ 2 = 4 * Λ + f 1 2 4 ^ 2 + f 1 2 5 ^ 2 + f 3 0 4 ^ 2 + f 3 0 5 ^ 2 + F 3 ![0, 2, 4] ^ 2
      + F 3 ![0, 2, 5] ^ 2 := by
    have a := r.s.ein 1; have b := r.s.ein 3
    rw [r.vz 1 (by decide), r.P5 1 (by decide), H2, W2, if_pos (by decide), if_neg (by decide)] at a
    rw [r.vz 3 (by decide), r.P5 3 (by decide), H3, W3, if_neg (by decide), if_pos (by decide)] at b
    unfold ric at a b
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, e1, e2, e3, e4, e5, e6, mul_zero, zero_mul,
      add_zero, zero_add, neg_zero, mul_neg, neg_mul, neg_neg] at a b
    linarith
  -- the `H` equation for `B = e^{13}`
  have ek : F 1 ![4] * F 3 ![1, 3, 4] = -f 1 2 4 * H ![2, 3, 4] - f 1 2 5 * H ![2, 3, 5] + f 3 0 4 * H ![0, 1, 4]
      + f 3 0 5 * H ![0, 1, 5] + F 3 ![0, 2, 4] * F 5 ![0, 1, 2, 3, 4] + F 3 ![0, 2, 5] * F 5 ![0, 1, 2, 3, 5] := by
    have a := r.s.KB 1 3
    rw [r.W5c.1, r.W5c.2] at a
    simp (disch := decide) only [Fin.sum_univ_six, r.an0, r.z4, r.z, r.ans, h1, h2, h3, e1, e2, e3, e4, e5, e6, r.hz1, r.hz2, r.hz,
      r.hs1, r.hs2, r.wz1, r.wz2, r.wz, r.ws1, r.ws2, r.vz, w, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
      mul_neg, neg_mul, neg_neg] at a
    linarith
  have hL := r.hL
  rw [H1, V] at hp
  have key : 4 * Λ * (F 1 ![4] ^ 2 + F 3 ![1, 3, 4] ^ 2) + (F 1 ![4] * f 1 2 4 + F 3 ![1, 3, 4] * H ![2, 3, 4]) ^ 2
      + (F 1 ![4] * f 1 2 5 + F 3 ![1, 3, 4] * H ![2, 3, 5]) ^ 2 + (F 1 ![4] * f 3 0 4 - F 3 ![1, 3, 4] * H ![0, 1, 4]) ^ 2
      + (F 1 ![4] * f 3 0 5 - F 3 ![1, 3, 4] * H ![0, 1, 5]) ^ 2
      + (F 1 ![4] * F 3 ![0, 2, 4] - F 3 ![1, 3, 4] * F 5 ![0, 1, 2, 3, 4]) ^ 2
      + (F 1 ![4] * F 3 ![0, 2, 5] - F 3 ![1, 3, 4] * F 5 ![0, 1, 2, 3, 5]) ^ 2 = 0 := by
    linear_combination (-F 1 ![4] ^ 2) * em - F 3 ![1, 3, 4] ^ 2 * hp + 2 * F 1 ![4] * F 3 ![1, 3, 4] * ek
  have pos : 0 < 4 * Λ * (F 1 ![4] ^ 2 + F 3 ![1, 3, 4] ^ 2) := by
    refine mul_pos (by linarith) (add_pos_of_pos_of_nonneg ?_ (sq_nonneg _))
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 r.f14))
  linarith [sq_nonneg (F 1 ![4] * f 1 2 4 + F 3 ![1, 3, 4] * H ![2, 3, 4]),
    sq_nonneg (F 1 ![4] * f 1 2 5 + F 3 ![1, 3, 4] * H ![2, 3, 5]), sq_nonneg (F 1 ![4] * f 3 0 4 - F 3 ![1, 3, 4] * H ![0, 1, 4]),
    sq_nonneg (F 1 ![4] * f 3 0 5 - F 3 ![1, 3, 4] * H ![0, 1, 5]),
    sq_nonneg (F 1 ![4] * F 3 ![0, 2, 4] - F 3 ![1, 3, 4] * F 5 ![0, 1, 2, 3, 4]),
    sq_nonneg (F 1 ![4] * F 3 ![0, 2, 5] - F 3 ![1, 3, 4] * F 5 ![0, 1, 2, 3, 5])]

/-! ## Reduction to rank one by rotations -/
theorem C1 (h2 : f 5 1 2 = 0) (h3 : f 5 1 3 = 0) : False := by
  obtain ⟨c, z, h, h'⟩ := ang0 (f 5 0 2) (f 5 0 3)
  have e : (2 : Fin 6) ≠ 3 := by decide
  have r' := r.gv e (by decide) (by decide) (by decide) (by decide) h
  have k3 : rotf (QGdS.gv 2 3 c z) f 5 0 3 = 0 := by rw [rotf_gv e]; simp only [mx]; norm_num; linarith
  have k4 : rotf (QGdS.gv 2 3 c z) f 5 1 2 = 0 := by rw [rotf_gv e]; simp only [mx]; norm_num; rw [h2, h3]; ring
  have k5 : rotf (QGdS.gv 2 3 c z) f 5 1 3 = 0 := by rw [rotf_gv e]; simp only [mx]; norm_num; rw [h2, h3]; ring
  by_cases k : rotf (QGdS.gv 2 3 c z) f 5 0 2 = 0
  · exact r'.p_ne k k3 k4 k5
  · exact r'.rank1 k k3 k4 k5

theorem C2 (h2 : f 5 1 2 = 0) (h3 : f 5 0 2 = 0) : False := by
  obtain ⟨c, z, h, h'⟩ := ang0 (f 5 0 3) (f 5 1 3)
  have e : (0 : Fin 6) ≠ 1 := by decide
  have r' := r.gv e (by decide) (by decide) (by decide) (by decide) h
  refine r'.C1 ?_ ?_
  · rw [rotf_gv e]; simp only [mx]; norm_num; rw [h2, h3]; ring
  · rw [rotf_gv e]; simp only [mx]; norm_num; linarith

theorem false : False := by
  obtain ⟨c, z, h, h'⟩ := ang0 (f 5 0 2) (f 5 1 2)
  have e : (0 : Fin 6) ≠ 1 := by decide
  have r' := r.gv e (by decide) (by decide) (by decide) (by decide) h
  have k : rotf (QGdS.gv 0 1 c z) f 5 1 2 = 0 := by rw [rotf_gv e]; simp only [mx]; norm_num; linarith
  by_cases a : rotf (QGdS.gv 0 1 c z) f 5 1 3 = 0
  · exact r'.C1 k a
  by_cases b : rotf (QGdS.gv 0 1 c z) f 5 0 2 = 0
  · exact r'.C2 k b
  · exact r'.rank2 k b a

end Fr55

theorem Sys55.false (s : Sys55 {0, 1} {2, 3} f H F J Λ t1 t2) (hL : 0 < Λ) : False := by
  obtain ⟨c, z, h, h'⟩ := ang0 (F 1 ![4]) (F 1 ![5])
  have e : (4 : Fin 6) ≠ 5 := by decide
  refine Fr55.false ⟨s.gv e (by decide) (by decide) h, hL, ?_⟩
  show rot (QGdS.gv 4 5 c z) (F 1) ![5] = 0
  rw [rot1_gv e]; simp only [mx]; norm_num; linarith
end

/-- **Theorem 4.** Type II supergravity on a six-dimensional group manifold with constant fluxes and smeared sources that form
exactly two sets along the disjoint pairs of directions `I` and `K` (in the paper `e₁ e₂` and `e₃ e₄`), with O5-planes in both.
The charges may have any sign. There is no solution with `Λ > 0`. -/
theorem no_deSitter_O5_O5 {D : Config 6} (hD : D.IsSolution) {I K : Finset (Fin 6)} (hI : I.card = 2) (hK : K.card = 2)
    (hd : Disjoint I K) (hOI : D.O I) (hOK : D.O K) (h : ∀ J, J ≠ I → J ≠ K → D.t J = 0) : ¬ 0 < D.Λ := by
  intro hL
  have hne : I ≠ K := fun e => by
    rw [e, disjoint_self] at hd
    have : K = ∅ := hd
    rw [this, card_empty] at hK; omega
  have cI : (Iᶜ).card = 4 := by rw [card_compl, hI]; simp
  have cK : (Kᶜ).card = 4 := by rw [card_compl, hK]; simp
  have sum2 : ∀ g : Finset (Fin 6) → ℝ, (∀ J, D.t J = 0 → g J = 0) → ∑ J, g J = g I + g K := by
    intro g hg
    rw [← sum_pair hne]
    refine (sum_subset (subset_univ _) fun J _ hJ => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hJ
    exact hg J (h J hJ.1 hJ.2)
  have hB : ∀ q, Even q → D.F q = 0 := by
    rcases hD.type with hA | hB
    · have a := hD.toCore.iia_t (by norm_num) hA I (by omega) (by omega)
      have b := hD.toCore.iia_t (by norm_num) hA K (by omega) (by omega)
      have l := hD.L1
      rw [sum2 D.t (fun _ h => h), a, b] at l
      have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
      linarith
    · exact hB
  have s : Sys55 I K D.f D.H D.F D.src D.Λ (D.t I) (D.t K) := by
    refine ⟨?_, hB, fun v => ?_, fun v hv hv' => ?_, hD.projf _ hOI, hD.projf _ hOK, hD.toCore.parH hOI, hD.toCore.parH hOK,
      hD.toCore.parF hOI cI 1 1 1 2 (by norm_num) (by norm_num), hD.toCore.parF hOK cK 1 1 1 2 (by norm_num) (by norm_num),
      hD.toCore.parF hOI cI 3 0 0 2 (by norm_num) (by norm_num), hD.toCore.parF hOK cK 3 0 0 2 (by norm_num) (by norm_num),
      hD.toCore.parF hOI cI 5 1 (-1) 1 (by norm_num) (by norm_num), hD.toCore.parF hOK cK 5 1 (-1) 1 (by norm_num) (by norm_num)⟩
    · have e := hD.eqs
      rw [sum2 D.t (fun _ h => h), sum2 (fun J => (6 - ((Jᶜ).card : ℝ)) * D.t J) (fun J h => by rw [h, mul_zero]), cI, cK] at e
      convert e using 1
      · funext x y
        rw [sum2 (fun J => if x ∈ J then D.t J else 0) fun J h => by rw [h, ite_self]]
      · push_cast; ring
    · show ∑ J, D.ε J * D.t J * perpVol J 2 v = 0
      rw [sum2 (fun J => D.ε J * D.t J * perpVol J 2 v) (fun J h => by rw [h]; ring), Torus.pv_deg (by omega), Torus.pv_deg (by omega)]
      simp
    · show ∑ J, D.ε J * D.t J * perpVol J 4 v = 0
      rw [sum2 (fun J => D.ε J * D.t J * perpVol J 4 v) (fun J h => by rw [h]; ring), pv_leg _ 4 hv, pv_leg _ 4 hv']
      simp
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hI
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 hK
  simp only [disjoint_insert_left, disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨⟨hac, had⟩, hbc, hbd⟩ := hd
  obtain ⟨R, hR, hb⟩ := exists_frame ![a, b, c, d, d, d] ({0, 1, 2, 3} : Finset (Fin 6)) (by
    intro i hi j hj e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd e hab
      | exact absurd e hcd
      | exact absurd e hac
      | exact absurd e had
      | exact absurd e hbc
      | exact absurd e hbd
      | exact absurd e.symm hab
      | exact absurd e.symm hcd
      | exact absurd e.symm hac
      | exact absurd e.symm had
      | exact absurd e.symm hbc
      | exact absurd e.symm hbd)
  refine (s.rotate hR (I' := {0, 1}) (K' := {2, 3}) ?_ ?_).false hL
  · have := hb {0, 1} (by decide); rwa [image_insert, image_singleton] at this
  · have := hb {2, 3} (by decide); rwa [image_insert, image_singleton] at this

end QGdS
#print axioms QGdS.no_deSitter_O5_O5
