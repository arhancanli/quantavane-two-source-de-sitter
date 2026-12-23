import QGdSTwFrame
import QGdSForm2

/-! # Theorem 5 (class m46): no solution with `Λ > 0`, one set of O4-planes along `e₄` and one set of O6-planes along `e₁ e₂ e₃`

Direct proof, without T-duality. Let `b = ⟨e₁,e₂,e₃⟩`, `n = ⟨e₅,e₆⟩`. The projections leave `[b, n] ⊂ ℝ e₄` (matrix `A`) and
`N = ad e₄ : b → n → b`. If `N = 0`, then `t₆ = 0`. If `N ≠ 0`, then `A` has rank at most one, `A = v ⊗ w`, and `N` vanishes
on `b ∩ v^⊥`. If `A = 0` or if `N` vanishes on `b`, a trace of the Einstein equation gives `Λ = 0`. Otherwise `dF₂ = 0` in the components
`(4, b, b)` leaves only one linear condition for `x ∈ b ∩ v^⊥` to satisfy `F₂(x, ·) = 0`; such a unit vector `x` is central, so
`Ric(x, x) ≥ 0`, but the Einstein equation gives `Ric(x, x) ≤ -2Λ`. -/

namespace QGdS
open Finset
set_option maxHeartbeats 1000000

/-- Type IIA with sources of dimension 4 (total charge `t4`) and 6 (total charge `t6`), `F₀ = F₆ = 0`. -/
structure EqA (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q) (S : Fin 6 → Fin 6 → ℝ)
    (J : (q : ℕ) → Ten 6 q) (Λ t4 t6 : ℝ) : Prop where
  E : Eqs f H F S J Λ (t4 + t6) (t4 + 3 * t6)
  Fo : ∀ q, Odd q → F q = 0
  F0 : F 0 = 0
  F6 : F 6 = 0

namespace EqA
variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q} {S : Fin 6 → Fin 6 → ℝ}
  {J : (q : ℕ) → Ten 6 q} {Λ t4 t6 : ℝ} (s : EqA f H F S J Λ t4 t6)
include s

theorem rotate {R : Fin 6 → Fin 6 → ℝ} (hR : Orth R) :
    EqA (rotf R f) (rot R H) (fun q => rot R (F q)) (conj R S) (fun q => rot R (J q)) Λ t4 t6 :=
  ⟨s.E.rotate hR, fun q hq => by funext v; show rot R (F q) v = 0; rw [s.Fo q hq, rot_zero],
    by funext v; show rot R (F 0) v = 0; rw [s.F0, rot_zero], by funext v; show rot R (F 6) v = 0; rw [s.F6, rot_zero]⟩

theorem nsum : ∑ q ∈ range 7, nsq (F q) = nsq (F 2) + nsq (F 4) := by
  simp only [sum_range_succ, sum_range_zero, s.Fo 1 (by decide), s.Fo 3 (by decide), s.Fo 5 (by decide), s.F0,
    s.F6, nsq_zero]
  ring

theorem traces : t4 = 6 * Λ + nsq H + nsq (F 4) ∧ t6 = nsq (F 2) - 2 * Λ - nsq H := by
  have h1 := s.E.L1; have h2 := s.E.L2
  rw [s.nsum] at h1
  simp only [sum_range_succ, sum_range_zero, s.Fo 1 (by decide), s.Fo 3 (by decide), s.Fo 5 (by decide), s.F0,
    s.F6, nsq_zero] at h2
  push_cast at h2
  exact ⟨by linarith, by linarith⟩

/-- Einstein equations, with the traces used. -/
theorem ein (x) : ric f x x = 1 / 2 * cip H H x x + 1 / 2 * (cip (F 2) (F 2) x x + cip (F 4) (F 4) x x)
    + 1 / 2 * S x x - 1 / 2 * (nsq (F 2) + nsq (F 4)) - Λ := by
  rw [s.E.ein x x, s.nsum, if_pos rfl]
  have e : ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x x = cip (F 2) (F 2) x x + cip (F 4) (F 4) x x := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero]
    have a1 : cip (F (0 + 1)) (F (0 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (0 + 1) = 0 from s.Fo 1 (by decide)]; rfl
    have a3 : cip (F (2 + 1)) (F (2 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (2 + 1) = 0 from s.Fo 3 (by decide)]; rfl
    have a5 : cip (F (4 + 1)) (F (4 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (4 + 1) = 0 from s.Fo 5 (by decide)]; rfl
    have a6 : cip (F (5 + 1)) (F (5 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (5 + 1) = 0 from s.F6]; rfl
    rw [a1, a3, a5, a6]
    show 0 + 0 + cip (F 2) (F 2) x x + 0 + cip (F 4) (F 4) x x + 0 + 0 = _
    ring
  rw [e]
  have := s.traces.1; have := s.traces.2
  linarith

/-- **The key step.** No central unit vector `x` with `S(x, x) = t₆` and `F₂(x, ·) = 0`. -/
theorem no_central (hL : 0 < Λ) {x : Fin 6} (hc : ∀ a b, f a x b = 0) (hS : S x x = t6) (hF : ∀ b, F 2 ![x, b] = 0) :
    False := by
  have r : 0 ≤ ric f x x := by
    unfold ric; simp only [hc]
    have : 0 ≤ ∑ b, ∑ c, f x b c * f x b c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
    simp; linarith
  have e2 : cip (F 2) (F 2) x x = 0 := by rw [cip2]; simp [hF]
  rw [s.ein x, hS, e2] at r
  linarith [cip_le s.E.altH x, cip_le (s.E.altF 4) x, s.traces.2]

end EqA

/-- The system in the frame of the paper: O4-planes along `e_3`, O6-planes along `e_0 e_1 e_2` (indices minus one). -/
structure Sys46 (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q)
    (J : (q : ℕ) → Ten 6 q) (Λ t4 t6 : ℝ) : Prop where
  s : EqA f H F (fun x y => if x = y then
    (if x ∈ ({3} : Finset (Fin 6)) then t4 else 0) + (if x ∈ ({0, 1, 2} : Finset (Fin 6)) then t6 else 0) else 0) J Λ t4 t6
  J3 : ∀ v, (∃ i, v i ∈ ({0, 1, 2} : Finset (Fin 6))) → J 3 v = 0
  pf : ∀ a b c, Odd (legs {3} ![a, b, c]) → f a b c = 0
  pf' : ∀ a b c, Odd (legs {0, 1, 2} ![a, b, c]) → f a b c = 0
  pH : ∀ v, Odd (legs {3} v + 1) → H v = 0
  pH' : ∀ v, Odd (legs {0, 1, 2} v + 1) → H v = 0
  p2 : ∀ v, Odd (legs {3} v + 0) → F 2 v = 0
  p2' : ∀ v, Odd (legs {0, 1, 2} v + 1) → F 2 v = 0
  p4 : ∀ v, Odd (legs {3} v + 1) → F 4 v = 0
  p4' : ∀ v, Odd (legs {0, 1, 2} v + 0) → F 4 v = 0

theorem sixv : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide

namespace Sys46
variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t4 t6 : ℝ} (s : Sys46 f H F J Λ t4 t6)
include s

theorem alg : AlgK 3 f := ⟨s.s.E.anti, s.s.E.jac, s.pf⟩

/-- `[b, b] = 0` and the other brackets that the projections exclude -/
theorem z (a b c : Fin 6) (h : Odd (legs {3} ![a, b, c]) ∨ Odd (legs {0, 1, 2} ![a, b, c])) : f a b c = 0 :=
  h.elim (s.pf a b c) (s.pf' a b c)
theorem an0 (a b) : f a b b = 0 := by linarith [s.s.E.anti a b b]

theorem ein (x) : ric f x x = 1 / 2 * cip H H x x + 1 / 2 * (cip (F 2) (F 2) x x + cip (F 4) (F 4) x x)
    + 1 / 2 * ((if x ∈ ({3} : Finset (Fin 6)) then t4 else 0) + (if x ∈ ({0, 1, 2} : Finset (Fin 6)) then t6 else 0))
    - 1 / 2 * (nsq (F 2) + nsq (F 4)) - Λ := by
  have h := s.s.ein x
  simp only [if_true] at h; exact h

theorem l3 {m : ℕ} {A : Ten 6 (m + 1)} (hA : Alt A) (hm : m = 1 ∨ m = 2)
    (h1 : ∀ v, Odd (legs {3} v + (m + 1)) → A v = 0) (v) (hv : ∃ i, v i = 3) : A v = 0 := by
  by_contra h0
  have hi := hA.inj h0
  obtain ⟨i, hi3⟩ := hv
  refine h0 (h1 v ?_)
  have : legs {3} v = m := by
    unfold legs
    have e : ∀ j, (if v j ∈ ({3} : Finset (Fin 6)) then 0 else 1) = if j = i then 0 else 1 := by
      intro j
      by_cases hj : j = i
      · rw [if_pos hj, hj, hi3]; rfl
      · rw [if_neg hj, if_neg]
        rw [mem_singleton]; exact fun e => hj (hi (e.trans hi3.symm))
    rw [sum_congr rfl fun j _ => e j, sum_ite, sum_const_zero, zero_add, sum_const, filter_ne' univ i,
      card_erase_of_mem (mem_univ i)]
    simp
  rw [this]; rcases hm with rfl | rfl <;> decide

theorem F2_3 (b) : F 2 ![3, b] = 0 := by
  by_cases hb : b = 3
  · rw [hb]; exact (s.s.E.altF 2).eq_zero (i := 0) (j := 1) (by decide) rfl
  · refine s.p2 _ ?_
    rcases sixv b with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl hb
theorem F2_bb (a b : Fin 6) (ha : a < 3) (hb : b < 3) : F 2 ![a, b] = 0 :=
  s.p2' _ (by revert ha hb; clear * -; revert a b; decide)

/-- `A = 0` is excluded by the trace of the Einstein equation over `e_4^⊥`. -/
theorem A_ne (hL : 0 < Λ) : ∃ a b, f 3 a b ≠ 0 := by
  by_contra h; push Not at h
  have tr := s.alg.trace_zero h
  have e : ∀ x, ric f x x = _ := s.ein
  rw [sum_congr rfl fun x _ => e x, e 3] at tr
  have h2 := sum_cip (F 2); have h3 := sum_cip H; have h4 := sum_cip (F 4)
  have c4 : cip (F 4) (F 4) 3 3 = nsq (F 4) := (nsq_eq_cip (s.s.E.altF 4) 3 fun v hv => s.p4 v (by
    have : legs {3} v = 4 := by
      unfold legs; simp [mem_singleton, hv]
    rw [this]; decide)).symm
  have c2 : cip (F 2) (F 2) 3 3 = 0 := by rw [cip2]; simp [s.F2_3]
  have c3 : cip H H 3 3 = 0 := cip_z _ _ fun u =>
    s.l3 s.s.E.altH (Or.inr rfl) (fun v hv => s.pH v (by rw [Nat.odd_iff] at hv ⊢; omega)) _ ⟨0, rfl⟩
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h2, h3, h4, c2, c3, c4, sum_const, card_univ, Fintype.card_fin] at tr
  have g : (∑ x : Fin 6, if x ∈ ({3} : Finset (Fin 6)) then t4 else 0)
      + (∑ x : Fin 6, if x ∈ ({0, 1, 2} : Finset (Fin 6)) then t6 else 0) = t4 + 3 * t6 := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp; ring
  rw [g] at tr
  simp at tr
  obtain ⟨t1, t2⟩ := s.s.traces
  rw [t1, t2] at tr
  linarith [nsq_nonneg (F 4)]

/-- legs along `e_5, e_6` -/
theorem legsn {m : ℕ} {A : Ten 6 (m + 1)} (hA : Alt A) (h : ∀ v, A v ≠ 0 → legs {0, 1, 2, 3} v = 1) :
    cip A A 4 4 + cip A A 5 5 = nsq A := by
  have := ip_legs hA hA ({0, 1, 2, 3} : Finset (Fin 6)) 1 h
  rw [show (({0, 1, 2, 3} : Finset (Fin 6))ᶜ) = {4, 5} by decide, sum_pair (by decide)] at this
  rw [this]; unfold nsq; push_cast; ring

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
omit s in
theorem legs4 : ∀ x y z u : Fin 6, (¬ Odd (legs {3} ![x, y, z, u] + 1) ∧ ¬ Odd (legs {0, 1, 2} ![x, y, z, u] + 0) ∧ x ≠ y ∧ x ≠ z ∧
    x ≠ u ∧ y ≠ z ∧ y ≠ u ∧ z ≠ u) → legs {0, 1, 2, 3} ![x, y, z, u] = 1 := by decide +kernel

/-- `N` does not vanish on `b`: otherwise the trace over the abelian ideal `⟨e_1, …, e_4⟩` gives `Λ = 0`. -/
theorem P_ne (hL : 0 < Λ) : ∃ a b, b < 3 ∧ f a 3 b ≠ 0 := by
  by_contra h; push Not at h
  have zz : ∀ a b c : Fin 6, Odd (legs {3} ![a, b, c]) ∨ Odd (legs {0, 1, 2} ![a, b, c]) → f a b c = 0 := s.z
  have an := s.s.E.anti
  have p : ∀ a b : Fin 6, b < 3 → f a 3 b = 0 := h
  have p' : ∀ a b : Fin 6, b < 3 → f a b 3 = 0 := fun a b hb => by rw [an, h a b hb, neg_zero]
  have q : ∀ i n : Fin 6, i < 3 → 3 < n → f i n 3 = -f i 3 n := fun i n _ _ => an i n 3
  have a : ∀ i n : Fin 6, i < 3 → 3 < n → f 3 n i = -f 3 i n := fun i n _ _ => an 3 n i
  have tr : ric f 0 0 + ric f 1 1 + ric f 2 2 + ric f 3 3 = 0 := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, zz, p, p', q, a, s.an0, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  rw [s.ein 0, s.ein 1, s.ein 2, s.ein 3] at tr
  have h2 := sum_cip (F 2); have h3 := sum_cip H; have h4 := sum_cip (F 4)
  rw [Fin.sum_univ_six] at h2 h3 h4
  have k2 := s.legsn (s.s.E.altF 2) fun v hv => by
    have hi := (s.s.E.altF 2).inj hv
    have h1 := mt (s.p2 v) hv; have h1' := mt (s.p2' v) hv
    have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have hd : v 0 ≠ v 1 := fun e => absurd (hi e) (by decide)
    rw [e] at h1 h1' ⊢
    revert hd h1 h1'; generalize v 0 = x; generalize v 1 = y; clear * -; revert x y; decide +kernel
  have k3 := s.legsn s.s.E.altH fun v hv => by
    have hi := s.s.E.altH.inj hv
    have h1 := mt (s.pH v) hv; have h1' := mt (s.pH' v) hv
    have e : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    have hd : v 0 ≠ v 1 := fun e => absurd (hi e) (by decide)
    have hd' : v 0 ≠ v 2 := fun e => absurd (hi e) (by decide)
    have hd2 : v 1 ≠ v 2 := fun e => absurd (hi e) (by decide)
    rw [e] at h1 h1' ⊢
    revert hd hd' hd2 h1 h1'; generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; clear * -; revert x y z; decide +kernel
  have k4 := s.legsn (s.s.E.altF 4) fun v hv => by
    have hi := (s.s.E.altF 4).inj hv
    have h1 := mt (s.p4 v) hv; have h1' := mt (s.p4' v) hv
    have e : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    have h01 : v 0 ≠ v 1 := fun e => absurd (hi e) (by decide)
    have h02 : v 0 ≠ v 2 := fun e => absurd (hi e) (by decide)
    have h03 : v 0 ≠ v 3 := fun e => absurd (hi e) (by decide)
    have h12 : v 1 ≠ v 2 := fun e => absurd (hi e) (by decide)
    have h13 : v 1 ≠ v 3 := fun e => absurd (hi e) (by decide)
    have h23 : v 2 ≠ v 3 := fun e => absurd (hi e) (by decide)
    rw [e] at h1 h1' ⊢
    exact legs4 _ _ _ _ ⟨h1, h1', h01, h02, h03, h12, h13, h23⟩
  push_cast at h2 h3 h4
  simp at tr
  obtain ⟨t1, t2⟩ := s.s.traces
  rw [t1, t2] at tr
  linarith

/-- If `N ≠ 0` there is no solution. -/
theorem N_ne_false (hL : 0 < Λ) (hN : ∃ a b, f a 3 b ≠ 0) : False := by
  have an := s.s.E.anti
  -- `A(i0, n0) ≠ 0`, `i0 ∈ b`, `n0 ∈ n`
  obtain ⟨i0, n0, hi0, hn0, hA⟩ : ∃ i n : Fin 6, i < 3 ∧ 3 < n ∧ f 3 i n ≠ 0 := by
    obtain ⟨a, b, h⟩ := s.A_ne hL
    by_cases c1 : a < 3 ∧ 3 < b
    · exact ⟨a, b, c1.1, c1.2, h⟩
    · by_cases c2 : b < 3 ∧ 3 < a
      · exact ⟨b, a, c2.1, c2.2, fun e => h (by rw [an, e, neg_zero])⟩
      · exact absurd (s.z 3 a b (by revert c1 c2; clear * -; revert a b; decide)) h
  obtain ⟨m0, i1, hi1, hP⟩ := s.P_ne hL
  have hb : ∀ i j : Fin 6, i < 3 → j < 3 → ∀ u, f u i j = 0 := fun i j hi hj u =>
    s.z u i j (by revert hi hj; clear * -; revert i j u; decide)
  -- the vector `x`
  obtain ⟨x, hx1, hx⟩ := exists_unit_perp (n := 6) (k := 5) (by norm_num)
    ![fun a => f 3 a n0, fun a => if a = 3 then 1 else 0, fun a => if a = 4 then 1 else 0, fun a => if a = 5 then 1 else 0,
      fun a => f 4 3 i1 * F 2 ![5, a] - f 5 3 i1 * F 2 ![4, a]]
  have x3 : x 3 = 0 := by have := hx 1; simpa using this
  have x4 : x 4 = 0 := by have := hx 2; simpa using this
  have x5 : x 5 = 0 := by have := hx 3; simpa using this
  have xz : ∀ a : Fin 6, ¬ a < 3 → x a = 0 := by
    intro a ha
    rcases sixv a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) ha
    · exact absurd (by decide) ha
    · exact absurd (by decide) ha
    · exact x3
    · exact x4
    · exact x5
  have hv : ∑ a, f 3 a n0 * x a = 0 := hx 0
  -- `A(x, ·) = 0`
  have hA0 : ∀ n, ∑ a, f 3 a n * x a = 0 := by
    intro n
    have k : ∀ a, f 3 i0 n0 * (f 3 a n * x a) = f 3 i0 n * (f 3 a n0 * x a) := by
      intro a
      by_cases ha : a < 3
      · have p := s.alg.plucker hN a n i0 n0
        rw [hb a i0 ha hi0 3, an 3 n i0] at p
        linear_combination x a * p
      · rw [xz a ha]; ring
    refine (mul_eq_zero.1 (?_ : f 3 i0 n0 * ∑ a, f 3 a n * x a = 0)).resolve_left hA
    rw [mul_sum, sum_congr rfl fun a _ => k a, ← mul_sum, hv, mul_zero]
  -- `N x = 0`
  have hN0 : ∀ e, ∑ a, f e 3 a * x a = 0 := by
    intro e
    have k : ∀ a, f 3 i0 n0 * (f e 3 a * x a) = f e 3 i0 * (f 3 a n0 * x a) := by
      intro a
      by_cases ha : a < 3
      · have p := s.alg.jacA e a n0 i0
        rw [hb i0 a hi0 ha 3, an 3 n0 i0] at p
        linear_combination (-x a) * p
      · rw [xz a ha]; ring
    refine (mul_eq_zero.1 (?_ : f 3 i0 n0 * ∑ a, f e 3 a * x a = 0)).resolve_left hA
    rw [mul_sum, sum_congr rfl fun a _ => k a, ← mul_sum, hv, mul_zero]
  -- `F₂(N e_i, x) = 0`
  have hd : ∑ u, f u 3 i1 * ∑ a, F 2 ![u, a] * x a = 0 := by
    have k : ∀ a, (∑ u, f u 3 i1 * F 2 ![u, a]) * x a = ∑ u, F 2 ![u, i1] * (f u 3 a * x a) := by
      intro a
      by_cases ha : a < 3
      · have p := s.s.E.bi2 ![3, i1, a]
        rw [s.J3 _ ⟨1, by show i1 ∈ _; revert hi1; clear * -; revert i1; decide⟩, s.s.F0, wedge_zero, dext_two an] at p
        simp only [Pi.zero_apply, sub_zero, neg_eq_zero, sum_add_distrib, hb i1 a hi1 ha, zero_mul, sum_const_zero,
          add_zero] at p
        have p' : ∑ u, f u a 3 * F 2 ![u, i1] = -∑ u, f u 3 a * F 2 ![u, i1] := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [an u a 3]; ring
        rw [p'] at p
        rw [show ∑ u, F 2 ![u, i1] * (f u 3 a * x a) = (∑ u, f u 3 a * F 2 ![u, i1]) * x a by
          rw [sum_mul]; exact sum_congr rfl fun u _ => by ring]
        linear_combination x a * p
      · rw [xz a ha]; simp
    calc ∑ u, f u 3 i1 * ∑ a, F 2 ![u, a] * x a = ∑ a, (∑ u, f u 3 i1 * F 2 ![u, a]) * x a := by
          simp only [mul_sum, sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun u _ => by ring
      _ = ∑ u, F 2 ![u, i1] * ∑ a, f u 3 a * x a := by
          rw [sum_congr rfl fun a _ => k a, sum_comm]; exact sum_congr rfl fun u _ => by rw [mul_sum]
      _ = 0 := by simp [hN0]
  have hc : f 4 3 i1 * (∑ a, F 2 ![5, a] * x a) - f 5 3 i1 * (∑ a, F 2 ![4, a] * x a) = 0 := by
    have := hx 4
    rw [← this, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by
      show _ = (f 4 3 i1 * F 2 ![5, a] - f 5 3 i1 * F 2 ![4, a]) * x a; ring
  have fz : ∀ u : Fin 6, u ≤ 3 → f u 3 i1 = 0 := fun u hu =>
    s.z u 3 i1 (by revert hu hi1; clear * -; revert u i1; decide)
  rw [Fin.sum_univ_six, fz 0 (by decide), fz 1 (by decide), fz 2 (by decide), fz 3 (by decide)] at hd
  have hP' : f 4 3 i1 ≠ 0 ∨ f 5 3 i1 ≠ 0 := by
    by_contra h; push Not at h
    rcases sixv m0 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hP (fz _ (by decide))
    · exact hP (fz _ (by decide))
    · exact hP (fz _ (by decide))
    · exact hP (fz _ (by decide))
    · exact hP h.1
    · exact hP h.2
  have hr : 0 < f 4 3 i1 ^ 2 + f 5 3 i1 ^ 2 := by
    rcases hP' with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (f 5 3 i1)]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (f 4 3 i1)]
  have y4 : ∑ a, F 2 ![4, a] * x a = 0 := by
    refine (mul_eq_zero.1 (?_ : (f 4 3 i1 ^ 2 + f 5 3 i1 ^ 2) * _ = 0)).resolve_left hr.ne'
    linear_combination f 4 3 i1 * hd - f 5 3 i1 * hc
  have y5 : ∑ a, F 2 ![5, a] * x a = 0 := by
    refine (mul_eq_zero.1 (?_ : (f 4 3 i1 ^ 2 + f 5 3 i1 ^ 2) * _ = 0)).resolve_left hr.ne'
    linear_combination f 5 3 i1 * hd + f 4 3 i1 * hc
  have hF : ∀ u, ∑ a, x a * F 2 ![a, u] = 0 := by
    intro u
    have k : ∑ a, x a * F 2 ![a, u] = -∑ a, F 2 ![u, a] * x a := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun a _ => by rw [(s.s.E.altF 2).two a u]; ring
    rw [k, neg_eq_zero]
    by_cases hu : u < 3
    · refine sum_eq_zero fun a _ => ?_
      by_cases ha : a < 3
      · rw [s.F2_bb u a hu ha, zero_mul]
      · rw [xz a ha, mul_zero]
    · rcases sixv u with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by decide) hu
      · exact absurd (by decide) hu
      · exact absurd (by decide) hu
      · simp [s.F2_3]
      · exact y4
      · exact y5
  -- `x` is central
  have hcen : ∀ a c, ∑ b, x b * f a b c = 0 := by
    intro a c
    by_cases ha : a = 3
    · rw [ha, ← hA0 c]; exact sum_congr rfl fun b _ => mul_comm _ _
    · by_cases hc3 : c = 3
      · rw [hc3, ← neg_eq_zero, ← hN0 a, ← sum_neg_distrib]; exact sum_congr rfl fun b _ => by rw [an a b 3]; ring
      · refine sum_eq_zero fun b _ => ?_
        by_cases hb3 : b < 3
        · rw [s.z a b c (by revert ha hc3 hb3; clear * -; revert a b c; decide), mul_zero]
        · rw [xz b hb3, zero_mul]
  -- the frame with `e_0 = x`
  obtain ⟨R, hR, hk⟩ := exists_orth ({0} : Finset (Fin 6)) (fun _ => x) (by
    intro i hi j hj
    rw [mem_singleton] at hi hj; rw [hi, hj, if_pos rfl, ← hx1]; exact sum_congr rfl fun a _ => by ring)
  have R0 : R 0 = x := hk 0 (by simp)
  refine (s.s.rotate hR).no_central hL (x := 0) ?_ ?_ ?_
  · intro a b
    show rot R (ften f) ![a, 0, b] = 0
    rw [rot3n]
    have : ∀ u, ∑ y, R 0 y * ∑ z, R b z * ften f ![u, y, z] = 0 := by
      intro u
      rw [R0]
      calc ∑ y, x y * ∑ z, R b z * f u y z = ∑ z, R b z * ∑ y, x y * f u y z := by
            simp only [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
        _ = 0 := by simp [hcen]
    simp [this]
  · unfold conj; rw [R0]
    have e : ∀ a, ∑ b, x a * x b * (if a = b then (if a ∈ ({3} : Finset (Fin 6)) then t4 else 0)
        + (if a ∈ ({0, 1, 2} : Finset (Fin 6)) then t6 else 0) else 0) = t6 * x a ^ 2 := by
      intro a
      rw [sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero]) (by simp), if_pos rfl]
      by_cases ha : a < 3
      · rw [if_neg (by revert ha; clear * -; revert a; decide), if_pos (by revert ha; clear * -; revert a; decide)]; ring
      · rw [xz a ha]; ring
    rw [sum_congr rfl fun a _ => e a, ← mul_sum, hx1, mul_one]
  · intro b
    show rot R (F 2) (Fin.cons 0 ![b]) = 0
    rw [rot_cons, R0]
    have : ∑ a, x a * rot R (fun w => F 2 (Fin.cons a w)) ![b] = rot R (fun w => ∑ a, x a * F 2 (Fin.cons a w)) ![b] := by
      rw [rot_sum]; exact sum_congr rfl fun a _ => (rot_mul _ _ _).symm
    rw [this]
    have z : (fun w : Fin 1 → Fin 6 => ∑ a, x a * F 2 (Fin.cons a w)) = 0 := by
      funext w; refine Eq.trans ?_ (hF (w 0))
      refine sum_congr rfl fun a _ => congrArg _ (congrArg (F 2) (funext fun i => ?_)); fin_cases i <;> rfl
    rw [z, rot_zero]

/-- `N = 0` gives `dF₂ = 0` in all components, so there is no D6-charge. -/
theorem J3_zero (hN : ∀ a b, f a 3 b = 0) (v) : J 3 v = 0 := by
  have an := s.s.E.anti
  have e : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [← s.s.E.bi2 v, s.s.F0, wedge_zero, e, dext_two an]
  have k : ∀ a b c, ∑ u, f u a b * F 2 ![u, c] = 0 := by
    intro a b c
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : u = 3
    · rw [hu, s.F2_3, mul_zero]
    · by_cases ha : a = 3
      · rw [ha, hN, zero_mul]
      · by_cases hb : b = 3
        · rw [hb, an, hN, neg_zero, zero_mul]
        · rw [s.alg.f3 hu ha hb, zero_mul]
  simp only [sum_add_distrib, k]; simp

end Sys46

/-- **Theorem 5.** Type II supergravity on a six-dimensional group manifold with constant fluxes and smeared sources that form
exactly two sets, one along `{k}` with O4-planes and one along `J` with O6-planes, `#J = 3`, `k ∉ J` (in the paper `e₄` and
`e₁ e₂ e₃`). The charges may have any sign. There is no solution with `Λ > 0`. -/
theorem no_deSitter_O4_O6 {D : Config 6} (hD : D.IsSolution) {k : Fin 6} {J : Finset (Fin 6)} (hJ : J.card = 3)
    (hk : k ∉ J) (hO4 : D.O {k}) (hO6 : D.O J) (h : ∀ I, I ≠ {k} → I ≠ J → D.t I = 0) : ¬ 0 < D.Λ := by
  intro hL
  have hne : ({k} : Finset (Fin 6)) ≠ J := fun e => hk (by rw [← e]; exact mem_singleton_self k)
  have hc : (({k} : Finset (Fin 6))ᶜ).card = 5 := by rw [card_compl]; simp
  have hcJ : (Jᶜ).card = 3 := by rw [card_compl, hJ]; simp
  by_cases ht : D.t J = 0
  · exact no_deSitter_O4 hD (card_singleton k) (fun I hI => by
      by_cases e : I = J
      · rw [e]; exact ht
      · exact h I hI e) hL
  have hA : ∀ q, Odd q → D.F q = 0 := by
    rcases hD.type with hA | hB
    · exact hA
    · exact absurd (hD.toCore.iib_t (by norm_num) hB J (by omega) (by omega) (by omega)) ht
  have sum2 : ∀ g : Finset (Fin 6) → ℝ, (∀ I, D.t I = 0 → g I = 0) → ∑ I, g I = g {k} + g J := by
    intro g hg
    rw [← sum_pair hne]
    refine (sum_subset (subset_univ _) fun I _ hI => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hI
    exact hg I (h I hI.1 hI.2)
  have p0 : D.F 0 = 0 := by
    funext v; exact hD.toCore.parF hO4 hc 0 1 2 3 (by norm_num) (by norm_num) v (by simp [legs])
  have p6 : D.F 6 = 0 := by
    funext v
    by_cases hv : Function.Injective v
    · apply hD.toCore.parF hO4 hc 6 0 (-1) 2 (by norm_num) (by norm_num)
      have hb := hv.bijective_of_finite
      rw [legs_single, hb.sum_comp (fun x => if x = k then 0 else 1)]
      clear * -; revert k; decide
    · simp only [Function.Injective, not_forall] at hv
      obtain ⟨a, b, h, hab⟩ := hv
      exact (hD.altF 6).eq_zero hab h
  -- the frame
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hJ
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨ka, kb, kc⟩ := hk
  obtain ⟨R, hR, hb⟩ := exists_frame ![a, b, c, k, k, k] ({0, 1, 2, 3} : Finset (Fin 6)) (by
    intro i hi j hj e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd e hab
      | exact absurd e hac
      | exact absurd e hbc
      | exact absurd e.symm hab
      | exact absurd e.symm hac
      | exact absurd e.symm hbc
      | exact absurd e ka
      | exact absurd e kb
      | exact absurd e kc
      | exact absurd e.symm ka
      | exact absurd e.symm kb
      | exact absurd e.symm kc)
  have b4 : ∀ x y, (x ∈ ({3} : Finset (Fin 6)) ↔ y ∈ ({k} : Finset (Fin 6))) ∨ R x y = 0 := by
    have := hb {3} (by decide); rwa [image_singleton] at this
  have b6 : ∀ x y, (x ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ y ∈ ({a, b, c} : Finset (Fin 6))) ∨ R x y = 0 := by
    have := hb {0, 1, 2} (by decide); rwa [image_insert, image_insert, image_singleton] at this
  have E0 : EqA D.f D.H D.F (fun x y => if x = y then (if x ∈ ({k} : Finset (Fin 6)) then D.t {k} else 0)
      + (if x ∈ ({a, b, c} : Finset (Fin 6)) then D.t {a, b, c} else 0) else 0) D.src D.Λ (D.t {k}) (D.t {a, b, c}) := by
    refine ⟨?_, hA, p0, p6⟩
    have e := hD.eqs
    rw [sum2 D.t (fun _ h => h), sum2 (fun I => (6 - ((Iᶜ).card : ℝ)) * D.t I) (fun I h => by rw [h, mul_zero]), hc, hcJ] at e
    convert e using 1
    · funext x y
      rw [sum2 (fun I => if x ∈ I then D.t I else 0) fun I h => by rw [h, ite_self]]
    · push_cast; ring
  have s : Sys46 (rotf R D.f) (rot R D.H) (fun q => rot R (D.F q)) (fun q => rot R (D.src q)) D.Λ (D.t {k}) (D.t {a, b, c}) := by
    refine ⟨?_, rot_meet b6 fun v hv => ?_, rotf_par b4 (hD.projf _ hO4), rotf_par b6 (hD.projf _ hO6),
      rot_par b4 (hD.toCore.parH hO4), rot_par b6 (hD.toCore.parH hO6),
      rot_par b4 (hD.toCore.parF hO4 hc 2 0 1 3 (by norm_num) (by norm_num)),
      rot_par b6 (hD.toCore.parF hO6 hcJ 2 1 0 1 (by norm_num) (by norm_num)),
      rot_par b4 (hD.toCore.parF hO4 hc 4 1 0 2 (by norm_num) (by norm_num)),
      rot_par b6 (hD.toCore.parF hO6 hcJ 4 0 (-1) 1 (by norm_num) (by norm_num))⟩
    · have e := E0.rotate hR
      convert e using 1
      funext x y
      exact (conj_diag hR (two_blocks b4 b6 (D.t {k}) (D.t {a, b, c})) x y).symm
    · show ∑ I, D.ε I * D.t I * perpVol I 3 v = 0
      rw [sum2 (fun I => D.ε I * D.t I * perpVol I 3 v) (fun I h => by rw [h]; ring), pv_leg _ 3 hv, Torus.pv_deg (by omega)]
      simp
  by_cases hN : ∃ x y, rotf R D.f x 3 y ≠ 0
  · exact s.N_ne_false hL hN
  · push Not at hN
    have j := s.J3_zero hN
    have j0 : ∀ v, D.src 3 v = 0 := fun v => by
      rw [← rot_inv hR (D.src 3) v, show rot R (D.src 3) = 0 from funext j, rot_zero]
    exact ht (hD.toCore.t_zero hcJ (j0 _))

end QGdS
#print axioms QGdS.no_deSitter_O4_O6
