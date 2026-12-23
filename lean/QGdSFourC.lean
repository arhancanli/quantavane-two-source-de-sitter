import QGdSFourB

/-! # One set of O4-planes: Step 3 -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {n m : ℕ}

theorem Alt.contract {A : Ten n (m + 1)} (hA : Alt A) (k : Fin n) :
    Alt (fun u : Fin m → Fin n => A (Fin.cons k u)) := by
  intro v σ
  have hv : (Fin.cons k (v ∘ σ) : Fin (m + 1) → Fin n)
      = Fin.cons k v ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  show A (Fin.cons k (v ∘ σ)) = _
  rw [hv, hA]; congr 1
  unfold sg; rw [Equiv.Perm.decomposeFin.symm_sign]; simp

theorem ip_eq_cip {A B : Ten n (m + 1)} (hA : Alt A) (hB : Alt B) (x : Fin n)
    (h : ∀ v, (∀ i, v i ≠ x) → A v = 0) (h' : ∀ v, (∀ i, v i ≠ x) → B v = 0) :
    ip A B = cip A B x x := by
  have p := nsq_eq_cip (A := fun v => A v + B v)
    (fun v σ => by show A _ + B _ = _; rw [hA, hB]; ring) x (fun v hv => by simp [h v hv, h' v hv])
  have q := nsq_eq_cip (A := fun v => A v - B v)
    (fun v σ => by show A _ - B _ = _; rw [hA, hB]; ring) x (fun v hv => by simp [h v hv, h' v hv])
  have e1 : nsq (fun v => A v + B v) - nsq (fun v => A v - B v) = 4 * ip A B := by
    have e : ∑ v, (A v + B v) * (A v + B v) - ∑ v, (A v - B v) * (A v - B v) = 4 * ∑ v, A v * B v := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun v _ => by ring
    show 1 / ((m + 1).factorial : ℝ) * ∑ v, (A v + B v) * (A v + B v)
      - 1 / ((m + 1).factorial : ℝ) * ∑ v, (A v - B v) * (A v - B v)
      = 4 * (1 / ((m + 1).factorial : ℝ) * ∑ v, A v * B v)
    linear_combination (1 / ((m + 1).factorial : ℝ)) * e
  have e2 : cip (fun v => A v + B v) (fun v => A v + B v) x x
      - cip (fun v => A v - B v) (fun v => A v - B v) x x = 4 * cip A B x x := by
    have e : ∑ v : Fin m → Fin n, (A (Fin.cons x v) + B (Fin.cons x v)) * (A (Fin.cons x v) + B (Fin.cons x v))
        - ∑ v : Fin m → Fin n, (A (Fin.cons x v) - B (Fin.cons x v)) * (A (Fin.cons x v) - B (Fin.cons x v))
        = 4 * ∑ v : Fin m → Fin n, A (Fin.cons x v) * B (Fin.cons x v) := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun v _ => by ring
    show 1 / (m.factorial : ℝ) * ∑ v : Fin m → Fin n,
        (A (Fin.cons x v) + B (Fin.cons x v)) * (A (Fin.cons x v) + B (Fin.cons x v))
      - 1 / (m.factorial : ℝ) * ∑ v : Fin m → Fin n,
        (A (Fin.cons x v) - B (Fin.cons x v)) * (A (Fin.cons x v) - B (Fin.cons x v))
      = 4 * (1 / (m.factorial : ℝ) * ∑ v : Fin m → Fin n, A (Fin.cons x v) * B (Fin.cons x v))
    linear_combination (1 / (m.factorial : ℝ)) * e
  linarith

/-- Norm and contractions of a three-form on `⟨e_1, …, e_5⟩` in components. -/
theorem three_comps {X : Ten 6 3} (hX : Alt X) (h0 : ∀ a b, X ![0, a, b] = 0) :
    nsq X = X ![1, 2, 3] ^ 2 + X ![1, 2, 4] ^ 2 + X ![1, 2, 5] ^ 2 + X ![1, 3, 4] ^ 2
      + X ![1, 3, 5] ^ 2 + X ![1, 4, 5] ^ 2 + X ![2, 3, 4] ^ 2 + X ![2, 3, 5] ^ 2
      + X ![2, 4, 5] ^ 2 + X ![3, 4, 5] ^ 2 ∧
    cip X X 2 2 = X ![1, 2, 3] ^ 2 + X ![1, 2, 4] ^ 2 + X ![1, 2, 5] ^ 2 + X ![2, 3, 4] ^ 2
      + X ![2, 3, 5] ^ 2 + X ![2, 4, 5] ^ 2 ∧
    cip X X 3 3 = X ![1, 2, 3] ^ 2 + X ![1, 3, 4] ^ 2 + X ![1, 3, 5] ^ 2 + X ![2, 3, 4] ^ 2
      + X ![2, 3, 5] ^ 2 + X ![3, 4, 5] ^ 2 ∧
    cip X X 4 4 = X ![1, 2, 4] ^ 2 + X ![1, 3, 4] ^ 2 + X ![1, 4, 5] ^ 2 + X ![2, 3, 4] ^ 2
      + X ![2, 4, 5] ^ 2 + X ![3, 4, 5] ^ 2 ∧
    cip X X 5 5 = X ![1, 2, 5] ^ 2 + X ![1, 3, 5] ^ 2 + X ![1, 4, 5] ^ 2 + X ![2, 3, 5] ^ 2
      + X ![2, 4, 5] ^ 2 + X ![3, 4, 5] ^ 2 ∧
    cip X X 3 4 = X ![1, 2, 3] * X ![1, 2, 4] + X ![1, 3, 5] * X ![1, 4, 5]
      + X ![2, 3, 5] * X ![2, 4, 5] ∧
    cip X X 3 5 = X ![1, 2, 3] * X ![1, 2, 5] - X ![1, 3, 4] * X ![1, 4, 5]
      - X ![2, 3, 4] * X ![2, 4, 5] ∧
    cip X X 4 5 = X ![1, 2, 4] * X ![1, 2, 5] + X ![1, 3, 4] * X ![1, 3, 5]
      + X ![2, 3, 4] * X ![2, 3, 5] := by
  have s1 : ∀ a b c, b < a → X ![a, b, c] = -X ![b, a, c] := fun a b c _ => (hX.three a b c).1
  have s2 : ∀ a b c, c < b → X ![a, b, c] = -X ![a, c, b] := fun a b c _ => (hX.three a b c).2
  have z1 : ∀ a c, X ![a, a, c] = 0 := fun a c => by linarith [(hX.three a a c).1]
  have z2 : ∀ a c, X ![a, c, c] = 0 := fun a c => by linarith [(hX.three a c c).2]
  have c0 : cip X X 0 0 = 0 := by rw [cip3]; simp [h0]
  have c1 : cip X X 1 1 = X ![1, 2, 3] ^ 2 + X ![1, 2, 4] ^ 2 + X ![1, 2, 5] ^ 2
      + X ![1, 3, 4] ^ 2 + X ![1, 3, 5] ^ 2 + X ![1, 4, 5] ^ 2 := by
    rw [cip3]; simp [Fin.sum_univ_six, s1, s2, z1, z2, h0]; ring
  have c2 : cip X X 2 2 = X ![1, 2, 3] ^ 2 + X ![1, 2, 4] ^ 2 + X ![1, 2, 5] ^ 2 + X ![2, 3, 4] ^ 2
      + X ![2, 3, 5] ^ 2 + X ![2, 4, 5] ^ 2 := by
    rw [cip3]; simp [Fin.sum_univ_six, s1, s2, z1, z2, h0]; ring
  have c3 : cip X X 3 3 = X ![1, 2, 3] ^ 2 + X ![1, 3, 4] ^ 2 + X ![1, 3, 5] ^ 2 + X ![2, 3, 4] ^ 2
      + X ![2, 3, 5] ^ 2 + X ![3, 4, 5] ^ 2 := by
    rw [cip3]; simp [Fin.sum_univ_six, s1, s2, z1, z2, h0]; ring
  have c4 : cip X X 4 4 = X ![1, 2, 4] ^ 2 + X ![1, 3, 4] ^ 2 + X ![1, 4, 5] ^ 2 + X ![2, 3, 4] ^ 2
      + X ![2, 4, 5] ^ 2 + X ![3, 4, 5] ^ 2 := by
    rw [cip3]; simp [Fin.sum_univ_six, s1, s2, z1, z2, h0]; ring
  have c5 : cip X X 5 5 = X ![1, 2, 5] ^ 2 + X ![1, 3, 5] ^ 2 + X ![1, 4, 5] ^ 2 + X ![2, 3, 5] ^ 2
      + X ![2, 4, 5] ^ 2 + X ![3, 4, 5] ^ 2 := by
    rw [cip3]; simp [Fin.sum_univ_six, s1, s2, z1, z2, h0]; ring
  refine ⟨?_, c2, c3, c4, c5, ?_, ?_, ?_⟩
  · have := sum_cip X
    rw [Fin.sum_univ_six, c0, c1, c2, c3, c4, c5] at this
    push_cast at this; linarith
  all_goals rw [cip3]; simp [Fin.sum_univ_six, s1, s2, z1, z2, h0]; ring

/-- The last step, equation (final) contracted with a unit vector `V ⊥ ζ, u`. -/
theorem core4 {L : ℝ} (hL : 0 < L) (μ a2 a3 a4 a5 h3 h4 h5 x34 x35 x45 h w2 w3 w4 w5 u34 u35 u45
    s3 s4 s5 z34 z35 z45 o V3 V4 V5 : ℝ)
    (e00 : 1 / 2 * (a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) - 1 / 2 * μ ^ 2
      = L + 1 / 2 * (s3 ^ 2 + s4 ^ 2 + s5 ^ 2 + z34 ^ 2 + z35 ^ 2 + z45 ^ 2 + o ^ 2))
    (e22 : -(1 / 2) * a2 ^ 2 + 1 / 2 * μ ^ 2 = 1 / 2 * (h3 ^ 2 + h4 ^ 2 + h5 ^ 2) + 1 / 2 * w2 ^ 2
      + 1 / 2 * (s3 ^ 2 + s4 ^ 2 + s5 ^ 2 + z34 ^ 2 + z35 ^ 2 + z45 ^ 2)
      - (2 * L + 1 / 2 * (h3 ^ 2 + h4 ^ 2 + h5 ^ 2 + x34 ^ 2 + x35 ^ 2 + x45 ^ 2 + h ^ 2)
        + 1 / 2 * (s3 ^ 2 + s4 ^ 2 + s5 ^ 2 + z34 ^ 2 + z35 ^ 2 + z45 ^ 2 + o ^ 2)))
    (e33 : -(1 / 2) * a3 ^ 2 = 1 / 2 * (h3 ^ 2 + x34 ^ 2 + x35 ^ 2 + h ^ 2)
      + 1 / 2 * (w3 ^ 2 + u34 ^ 2 + u35 ^ 2) + 1 / 2 * (s3 ^ 2 + z34 ^ 2 + z35 ^ 2 + o ^ 2)
      - (2 * L + 1 / 2 * (h3 ^ 2 + h4 ^ 2 + h5 ^ 2 + x34 ^ 2 + x35 ^ 2 + x45 ^ 2 + h ^ 2)
        + 1 / 2 * (s3 ^ 2 + s4 ^ 2 + s5 ^ 2 + z34 ^ 2 + z35 ^ 2 + z45 ^ 2 + o ^ 2)))
    (e44 : -(1 / 2) * a4 ^ 2 = 1 / 2 * (h4 ^ 2 + x34 ^ 2 + x45 ^ 2 + h ^ 2)
      + 1 / 2 * (w4 ^ 2 + u34 ^ 2 + u45 ^ 2) + 1 / 2 * (s4 ^ 2 + z34 ^ 2 + z45 ^ 2 + o ^ 2)
      - (2 * L + 1 / 2 * (h3 ^ 2 + h4 ^ 2 + h5 ^ 2 + x34 ^ 2 + x35 ^ 2 + x45 ^ 2 + h ^ 2)
        + 1 / 2 * (s3 ^ 2 + s4 ^ 2 + s5 ^ 2 + z34 ^ 2 + z35 ^ 2 + z45 ^ 2 + o ^ 2)))
    (e55 : -(1 / 2) * a5 ^ 2 = 1 / 2 * (h5 ^ 2 + x35 ^ 2 + x45 ^ 2 + h ^ 2)
      + 1 / 2 * (w5 ^ 2 + u35 ^ 2 + u45 ^ 2) + 1 / 2 * (s5 ^ 2 + z35 ^ 2 + z45 ^ 2 + o ^ 2)
      - (2 * L + 1 / 2 * (h3 ^ 2 + h4 ^ 2 + h5 ^ 2 + x34 ^ 2 + x35 ^ 2 + x45 ^ 2 + h ^ 2)
        + 1 / 2 * (s3 ^ 2 + s4 ^ 2 + s5 ^ 2 + z34 ^ 2 + z35 ^ 2 + z45 ^ 2 + o ^ 2)))
    (e34 : -(1 / 2) * (a3 * a4) = 1 / 2 * (h3 * h4 + x35 * x45) + 1 / 2 * (w3 * w4 + u35 * u45)
      + 1 / 2 * (s3 * s4 + z35 * z45))
    (e35 : -(1 / 2) * (a3 * a5) = 1 / 2 * (h3 * h5 - x34 * x45) + 1 / 2 * (w3 * w5 - u34 * u45)
      + 1 / 2 * (s3 * s5 - z34 * z45))
    (e45 : -(1 / 2) * (a4 * a5) = 1 / 2 * (h4 * h5 + x34 * x35) + 1 / 2 * (w4 * w5 + u34 * u35)
      + 1 / 2 * (s4 * s5 + z34 * z35))
    (nW : w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2 + u34 ^ 2 + u35 ^ 2 + u45 ^ 2
      = 2 * L + (h3 ^ 2 + h4 ^ 2 + h5 ^ 2 + x34 ^ 2 + x35 ^ 2 + x45 ^ 2 + h ^ 2))
    (hV : V3 ^ 2 + V4 ^ 2 + V5 ^ 2 = 1) (hz : V3 * z45 - V4 * z35 + V5 * z34 = 0)
    (hu : V3 * u45 - V4 * u35 + V5 * u34 = 0) : False := by
  have hU : u34 ^ 2 + u35 ^ 2 + u45 ^ 2 = 12 * L + (x34 ^ 2 + x35 ^ 2 + x45 ^ 2)
      + (s3 ^ 2 + s4 ^ 2 + s5 ^ 2) + (h3 ^ 2 + h4 ^ 2 + h5 ^ 2) := by linarith
  have key : (a3 * V3 + a4 * V4 + a5 * V5) ^ 2 + (h3 * V3 + h4 * V4 + h5 * V5) ^ 2
      + (s3 * V3 + s4 * V4 + s5 * V5) ^ 2 + (w3 * V3 + w4 * V4 + w5 * V5) ^ 2
      + (V3 ^ 2 + V4 ^ 2 + V5 ^ 2) * (8 * L)
      + ((V3 * x35 + V4 * x45) ^ 2 + (V3 * x34 - V5 * x45) ^ 2 + (V4 * x34 + V5 * x35) ^ 2) = 0 := by
    linear_combination (-2) * V3 ^ 2 * e33 - 2 * V4 ^ 2 * e44 - 2 * V5 ^ 2 * e55
      - 4 * V3 * V4 * e34 - 4 * V3 * V5 * e35 - 4 * V4 * V5 * e45
      - (V3 ^ 2 + V4 ^ 2 + V5 ^ 2) * hU + (V3 * z45 - V4 * z35 + V5 * z34) * hz
      + (V3 * u45 - V4 * u35 + V5 * u34) * hu
  rw [hV] at key
  have : 0 ≤ (a3 * V3 + a4 * V4 + a5 * V5) ^ 2 + (h3 * V3 + h4 * V4 + h5 * V5) ^ 2
      + (s3 * V3 + s4 * V4 + s5 * V5) ^ 2 + (w3 * V3 + w4 * V4 + w5 * V5) ^ 2
      + ((V3 * x35 + V4 * x45) ^ 2 + (V3 * x34 - V5 * x45) ^ 2 + (V4 * x34 + V5 * x35) ^ 2) := by
    positivity
  linarith

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

/-- **Step 3**: the algebra (red) has no solution with `Λ > 0`. -/
theorem Sys4.final (s : Sys4 0 f H F J Λ t) (hL : 0 < Λ)
    (n1 : ∀ i j, i ≠ 1 → j ≠ 1 → f 0 i j = 0) (n2 : ∀ i j, ¬ (i = 2 ∧ j = 1) → f i 0 j = 0)
    (n3 : f 2 0 1 ≠ 0) : False := by
  have an := s.E.anti
  have aW := (s.E.altF 2).two
  have dW : ∀ a, F 2 ![a, a] = 0 := fun a => by linarith [aW a a]
  -- structure constants
  have f3 : ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → f x y z = 0 := fun x y z => s.f3
  have n2' : ∀ i j, ¬ (i = 2 ∧ j = 1) → f i j 0 = 0 := fun i j h => by rw [an, n2 i j h, neg_zero]
  have n4 : f 2 1 0 = -f 2 0 1 := an _ _ _
  have n5 : ∀ j, j ≠ 1 → f 0 j 1 = -f 0 1 j := fun j _ => an _ _ _
  have n6 : f 0 1 1 = 0 := s.faa _ _
  -- `F₄ = e⁰ ∧ Ω`
  set Om : Ten 6 3 := fun u => F 4 (Fin.cons 0 u) with hOm
  have aO : Alt Om := (s.E.altF 4).contract 0
  have O0 : ∀ a b, Om ![0, a, b] = 0 := fun a b =>
    (s.E.altF 4).eq_zero (i := 0) (j := 1) (by decide) rfl
  have cO : ∀ x y, x ≠ 0 → y ≠ 0 → cip (F 4) (F 4) x y = cip Om Om x y := by
    intro x y hx hy
    have := ip_eq_cip ((s.E.altF 4).contract x) ((s.E.altF 4).contract y) 0
      (fun v hv => s.G0 _ (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [hx, hv]))
      (fun v hv => s.G0 _ (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [hy, hv]))
    have e1 : cip (F 4) (F 4) x y = ip (fun u : Fin 3 → Fin 6 => F 4 (Fin.cons x u))
      (fun u => F 4 (Fin.cons y u)) := rfl
    rw [e1, this]; unfold cip
    congr 1; refine sum_congr rfl fun v _ => ?_
    have sw : ∀ x : Fin 6, F 4 (Fin.cons x (Fin.cons 0 v)) = -Om (Fin.cons x v) := by
      intro x
      rw [hOm, ← (s.E.altF 4).swap (Fin.cons 0 (Fin.cons x v)) (i := 0) (j := 1) (by decide)]
      congr 1; funext i; fin_cases i <;> rfl
    show F 4 (Fin.cons x (Fin.cons 0 v)) * F 4 (Fin.cons y (Fin.cons 0 v)) = _
    rw [sw, sw]; ring
  have nO : nsq (F 4) = nsq Om := s.nsqG
  -- consequences of `dH = 0`, `dF₂ = 0` and the `F₄` equation
  have h23 : ∀ i j, i ≠ 1 → j ≠ 1 → H ![2, i, j] = 0 := by
    intro i j hi hj
    have := s.E.dH ![0, 1, i, j]
    rw [dext_three an s.E.altH, neg_eq_zero, sum_eq_single 2] at this
    · rw [n2 2 i (by tauto), n2 2 j (by tauto)] at this
      by_cases i0 : i = 0
      · rw [i0, (s.E.altH.three 2 0 j).1, s.Hk, neg_zero]
      by_cases j0 : j = 0
      · rw [j0, (s.E.altH.three 2 i 0).2, (s.E.altH.three 2 0 i).1, s.Hk]; ring
      rw [f3 2 1 i (by decide) (by decide) i0, f3 2 1 j (by decide) (by decide) j0,
        f3 2 i j (by decide) i0 j0] at this
      simpa [n3] using this
    · intro u _ hu
      rw [n2 u 1 (by tauto), n2 u i (by tauto), n2 u j (by tauto)]
      by_cases u0 : u = 0
      · rw [u0]; simp [s.Hk]
      have x : ∀ a, H ![u, 0, a] = 0 := fun a => by rw [(s.E.altH.three u 0 a).1, s.Hk, neg_zero]
      simp [x]
    · simp
  have w2 : ∀ j, j ≠ 1 → F 2 ![2, j] = 0 := by
    intro j hj
    have h2 := s.E.bi2 ![0, 1, j]
    rw [s.J3, s.F0, wedge_zero, dext_two an] at h2
    simp only [Pi.zero_apply, sub_zero, neg_eq_zero] at h2
    rw [sum_eq_single 2] at h2
    · rw [s.Wk', n2' 2 j (by tauto)] at h2; simpa [n3] using h2
    · intro u _ hu
      rw [s.Wk', n2 u 1 (by tauto), n2' u j (by tauto)]; ring
    · simp
  have fz : ∀ i, i ≠ 0 → i ≠ 2 → ∀ b c, f i b c = 0 := by
    intro i i0 i2 b c
    by_cases b0 : b = 0
    · rw [b0]; exact n2 i c (by tauto)
    by_cases c0 : c = 0
    · rw [c0]; exact n2' i b (by tauto)
    exact f3 i b c i0 b0 c0
  have o1 : ∀ i j, i ≠ 0 → i ≠ 2 → j ≠ 0 → j ≠ 2 → Om ![1, i, j] = 0 := by
    intro i j i0 i2 j0 j2
    have fl := flux_four (F 4) (s.E.altF 4) (fun C hC => by
      have := s.E.fluxC 2 C hC
      have h6 : F (3 + (2 + 1)) = 0 := s.F6
      rw [h6] at this
      simpa [ip] using this) ![2, i, j]
    rw [asym_three] at fl
    change (∑ b, ∑ c, f 2 b c * F 4 ![b, c, i, j]) - (∑ b, ∑ c, f 2 b c * F 4 ![b, c, j, i])
      - (∑ b, ∑ c, f i b c * F 4 ![b, c, 2, j]) + (∑ b, ∑ c, f i b c * F 4 ![b, c, j, 2])
      - (∑ b, ∑ c, f j b c * F 4 ![b, c, i, 2]) + (∑ b, ∑ c, f j b c * F 4 ![b, c, 2, i]) = 0 at fl
    simp only [fz i i0 i2, fz j j0 j2, zero_mul, sum_const_zero] at fl
    have e : ∀ i j, ∑ b, ∑ c, f 2 b c * F 4 ![b, c, i, j] = 2 * f 2 0 1 * Om ![1, i, j] := by
      intro i j
      have g : F 4 ![1, 0, i, j] = -F 4 ![0, 1, i, j] := by
        rw [← (s.E.altF 4).swap ![0, 1, i, j] (i := 0) (j := 1) (by decide)]
        congr 1; funext k; fin_cases k <;> rfl
      have r : ∀ b c, f 2 b c * F 4 ![b, c, i, j] = (if b = 0 then (if c = 1 then
          f 2 0 1 * F 4 ![0, 1, i, j] else 0) else 0) + (if b = 1 then (if c = 0 then
          f 2 0 1 * F 4 ![0, 1, i, j] else 0) else 0) := by
        intro b c
        by_cases b0 : b = 0
        · by_cases c1 : c = 1
          · simp [b0, c1]
          · simp [b0, c1, n2 2 c (by tauto)]
        by_cases c0 : c = 0
        · by_cases b1 : b = 1
          · simp [b1, c0, n4, g]
          · simp [b0, b1, c0, n2' 2 b (by tauto)]
        · simp [b0, c0, f3 2 b c (by decide) b0 c0]
      rw [sum_congr rfl fun b _ => sum_congr rfl fun c _ => r b c]
      simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
      show _ = 2 * f 2 0 1 * F 4 ![0, 1, i, j]
      ring
    rw [e, e, (aO.three 1 j i).2] at fl
    have : f 2 0 1 * Om ![1, i, j] = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left n3
  -- the Einstein equations
  obtain ⟨nH, hH2, hH3, hH4, hH5, hH34, hH35, hH45⟩ := three_comps s.E.altH s.Hk
  obtain ⟨nOm, hO2, hO3, hO4, hO5, hO34, hO35, hO45⟩ := three_comps aO O0
  have nW : nsq (F 2) = F 2 ![1, 2] ^ 2 + F 2 ![1, 3] ^ 2 + F 2 ![1, 4] ^ 2 + F 2 ![1, 5] ^ 2
      + F 2 ![3, 4] ^ 2 + F 2 ![3, 5] ^ 2 + F 2 ![4, 5] ^ 2 := by
    rw [nsq2]
    simp only [Fin.sum_univ_six, s.Wk, s.Wk', dW, w2 3 (by decide), w2 4 (by decide), w2 5 (by decide),
      aW 2 1, aW 3 1, aW 4 1, aW 5 1, aW 3 2, aW 4 2, aW 5 2, aW 4 3, aW 5 3, aW 5 4]
    ring
  simp only [h23 3 4 (by decide) (by decide), h23 3 5 (by decide) (by decide),
    h23 4 5 (by decide) (by decide)] at nH hH2 hH3 hH4 hH5 hH34 hH35 hH45
  simp only [o1 3 4 (by decide) (by decide) (by decide) (by decide),
    o1 3 5 (by decide) (by decide) (by decide) (by decide),
    o1 4 5 (by decide) (by decide) (by decide) (by decide)] at nOm hO2 hO3 hO4 hO5 hO34 hO35 hO45
  have E0 := s.ric_kk
  have E22 := s.ein 2 2; have E33 := s.ein 3 3; have E44 := s.ein 4 4; have E55 := s.ein 5 5
  have E34 := s.ein 3 4; have E35 := s.ein 3 5; have E45 := s.ein 4 5
  rw [if_pos rfl, if_neg (by decide)] at E22 E33 E44 E55
  rw [if_neg (by decide)] at E34 E35 E45
  rw [cO _ _ (by decide) (by decide), cip2] at E22 E33 E44 E55 E34 E35 E45
  rw [nO, nOm] at E0
  rw [hH2, hO2, nO, nOm, nH] at E22; rw [hH3, hO3, nO, nOm, nH] at E33
  rw [hH4, hO4, nO, nOm, nH] at E44; rw [hH5, hO5, nO, nOm, nH] at E55
  rw [hH34, hO34] at E34; rw [hH35, hO35] at E35; rw [hH45, hO45] at E45
  have r0 : ric f 0 0 = 1 / 2 * (f 0 1 2 ^ 2 + f 0 1 3 ^ 2 + f 0 1 4 ^ 2 + f 0 1 5 ^ 2)
      - 1 / 2 * f 2 0 1 ^ 2 := by
    unfold ric; simp [Fin.sum_univ_six, n1, n2, n2', n4, n5, n6]; ring
  have rr : ∀ x y, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → ric f x y
      = -(1 / 2) * (f 0 1 x * f 0 1 y) + 1 / 2 * (f x 0 1 * f y 0 1) := by
    intro x y x0 x1 y0 y1
    have q0 : ∀ x, x ≠ 0 → x ≠ 1 → ∀ a c, a ≠ 0 → f a x c = 0 := by
      intro x x0 x1 a c ha
      by_cases hc : c = 0
      · rw [hc, n2' a x (by tauto)]
      · exact f3 a x c ha x0 hc
    have q1 : ∀ x, x ≠ 1 → ∀ c, c ≠ 1 → f 0 x c = 0 := fun x x1 c hc => n1 x c x1 hc
    have t1 : ∑ a, ∑ c, f a x c * f c y a = 0 := by
      refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
      by_cases ha : a = 0
      · by_cases hc : c = 0
        · rw [ha, hc, q1 x x1 0 (by decide), zero_mul]
        · rw [q0 y y0 y1 c a hc, mul_zero]
      · rw [q0 x x0 x1 a c ha, zero_mul]
    have t2 : ∑ a, ∑ c, f a x c * f a y c = f 0 1 x * f 0 1 y := by
      rw [sum_eq_single 0 (fun a _ ha => sum_eq_zero fun c _ => by rw [q0 x x0 x1 a c ha, zero_mul])
        (by simp), sum_eq_single 1 (fun c _ hc => by rw [q1 x x1 c hc, zero_mul]) (by simp),
        n5 x x1, n5 y y1]; ring
    have t3 : ∑ b, ∑ c, f x b c * f y b c = 2 * (f x 0 1 * f y 0 1) := by
      have u1 : ∀ c, c ≠ 1 → f x 0 c = 0 := fun c hc => n2 x c (by tauto)
      have u2 : ∀ b c, b ≠ 0 → c ≠ 0 → f x b c = 0 := fun b c hb hc => f3 x b c x0 hb hc
      have u3 : ∀ b, b ≠ 1 → f x b 0 = 0 := fun b hb => n2' x b (by tauto)
      simp [Fin.sum_univ_six, u1, u2, u3]
      rw [an x 1 0, an y 1 0]; ring
    unfold ric; rw [t1, t2, t3]; ring
  rw [r0] at E0
  rw [rr _ _ (by decide) (by decide) (by decide) (by decide)] at E22 E33 E44 E55 E34 E35 E45
  simp only [Fin.sum_univ_six, s.Wk, s.Wk', dW, w2 3 (by decide), w2 4 (by decide), w2 5 (by decide),
      aW 2 1, aW 3 1, aW 4 1, aW 5 1, aW 3 2, aW 4 2, aW 5 2, aW 4 3, aW 5 3, aW 5 4,
      n2 3 1 (by decide), n2 4 1 (by decide), n2 5 1 (by decide)]
    at E22 E33 E44 E55 E34 E35 E45
  have hW := s.traces.2
  rw [nW, nH] at hW
  obtain ⟨V, VV, hV⟩ := exists_unit_perp (n := 3) (k := 2) (by norm_num)
    ![![Om ![2, 4, 5], -Om ![2, 3, 5], Om ![2, 3, 4]], ![F 2 ![4, 5], -F 2 ![3, 5], F 2 ![3, 4]]]
  have V1 := hV 0; have V2 := hV 1
  simp [Fin.sum_univ_three] at VV V1 V2
  refine core4 hL (f 2 0 1) (f 0 1 2) (f 0 1 3) (f 0 1 4) (f 0 1 5) (H ![1, 2, 3]) (H ![1, 2, 4])
    (H ![1, 2, 5]) (H ![1, 3, 4]) (H ![1, 3, 5]) (H ![1, 4, 5]) (H ![3, 4, 5]) (F 2 ![1, 2])
    (F 2 ![1, 3]) (F 2 ![1, 4]) (F 2 ![1, 5]) (F 2 ![3, 4]) (F 2 ![3, 5]) (F 2 ![4, 5])
    (Om ![1, 2, 3]) (Om ![1, 2, 4]) (Om ![1, 2, 5]) (Om ![2, 3, 4]) (Om ![2, 3, 5]) (Om ![2, 4, 5])
    (Om ![3, 4, 5]) (V 0) (V 1) (V 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ VV ?_ ?_
  · linear_combination E0
  · linear_combination E22
  · linear_combination E33
  · linear_combination E44
  · linear_combination E55
  · linear_combination E34
  · linear_combination E35
  · linear_combination E45
  · linear_combination hW
  · linear_combination V1
  · linear_combination V2

end QGdS
