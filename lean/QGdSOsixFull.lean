import QGdSOsix
import QGdSFourA
import QGdSFrame

/-! # One set of O6-planes, `d = 4`, `Λ > 0`: the transverse directions generate the algebra

`[g₁, g₁] = g₀` (Lemma 6.1 of the paper), by a shorter argument without Milnor's classification: if a unit vector
`Y ∈ g₀` is orthogonal to the ideal `[g₁, g₁] ≠ 0`, then `Ric(Y, Y) ≤ 0`, but the Einstein equation gives `≥ Λ`. -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

/-- For every unit vector `Y ∈ g₀` there are `X, X' ∈ g₁` with `⟨[X, X'], Y⟩ ≠ 0`. -/
theorem o6_full {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) {Y : Fin 6 → ℝ} (hY : ∑ a, Y a ^ 2 = 1)
    (h0 : ∀ a, a ∉ I → Y a = 0) : ∃ i j, i ∉ I ∧ j ∉ I ∧ ∑ a, Y a * D.f a i j ≠ 0 := by
  by_contra hA
  push Not at hA
  have hc : (Iᶜ).card = 3 := by rw [card_compl, hI]; rfl
  have T : ∑ J, D.t J = D.t I := sum_eq_single I (fun J _ hJ => h J hJ) (by simp)
  have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
  have L1 := hD.L1
  rw [T] at L1
  have hO : D.O I := by by_contra h'; linarith [hD.dbrane _ h']
  have pf := hD.projf I hO
  have lg : ∀ a b c : Fin 6, legs I ![a, b, c] = (if a ∈ I then 0 else 1) + (if b ∈ I then 0 else 1)
      + (if c ∈ I then 0 else 1) := fun a b c => by
    unfold legs; rw [Fin.sum_univ_three]; rfl
  -- `[g₁, g₁] ≠ 0`
  obtain ⟨i, j, u0, hi, hj, hu0⟩ : ∃ i j u, i ∉ I ∧ j ∉ I ∧ D.f u i j ≠ 0 := by
    by_contra hz
    push Not at hz
    refine no_deSitter_O6_of_killing hD.toCore hI h (le_of_eq ?_) hL
    refine (sum_eq_zero fun x hx => sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_).symm
    have hx' : x ∉ I := mem_compl.1 hx
    by_cases hc : c ∈ I
    · refine mul_eq_zero_of_right _ ?_
      by_cases ha : a ∈ I
      · exact pf _ _ _ (by rw [lg]; simp only [hc, hx', ha, if_true, if_false]; decide)
      · exact hz x a c hx' ha
    · exact mul_eq_zero_of_left (hz x c a hx' hc) _
  obtain ⟨y0, y1, y2, h01, h02, h12, eI⟩ := card_eq_three.1 hI
  have m0 : y0 ∈ I := by rw [eI]; simp
  have m1 : y1 ∈ I := by rw [eI]; simp
  have m2 : y2 ∈ I := by rw [eI]; simp
  have mI : ∀ u, u ∈ I → u = y0 ∨ u = y1 ∨ u = y2 := fun u hu => by rw [eI] at hu; simpa using hu
  have sumI : ∀ φ : Fin 6 → ℝ, ∑ u ∈ I, φ u = φ y0 + φ y1 + φ y2 := by
    intro φ
    rw [eI, sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton]; ring
  have sum3 : ∀ φ : Fin 6 → ℝ, (∀ u, u ∉ I → φ u = 0) → ∑ u, φ u = φ y0 + φ y1 + φ y2 := by
    intro φ hφ
    rw [← sumI, sum_subset (subset_univ I) fun u _ hu => hφ u hu]
  have le3 : ∀ φ : Fin 6 → ℝ, (∀ u, 0 ≤ φ u) → φ y0 + φ y1 + φ y2 ≤ ∑ u, φ u := by
    intro φ hφ
    rw [← sumI]; exact sum_le_sum_of_subset_of_nonneg (subset_univ I) fun u _ _ => hφ u
  -- the frame with `e_{y0} = Y`
  have ny : ∀ i, i ∉ I → i ≠ y0 := fun i hi e => hi (e ▸ m0)
  obtain ⟨R, hR, hRs⟩ := exists_orth (insert y0 Iᶜ)
    (fun i => if i = y0 then Y else fun b => if b = i then (1 : ℝ) else 0) (by
      intro a ha b hb
      rcases mem_insert.1 ha with ha | ha <;> rcases mem_insert.1 hb with hb | hb
      · rw [ha, hb]; simp only [eq_self, if_true]; rw [← hY]; exact sum_congr rfl fun _ _ => (sq _).symm
      · have hb' := mem_compl.1 hb
        rw [ha, if_neg (ny b hb').symm]
        simp [ny b hb', h0 b hb']
      · have ha' := mem_compl.1 ha
        rw [hb, if_neg (ny a ha')]
        simp [ny a ha', h0 a ha']
      · have ha' := mem_compl.1 ha; have hb' := mem_compl.1 hb
        rcases eq_or_ne a b with rfl | hab
        · simp [ny a ha']
        · simp [ny a ha', ny b hb', hab, hab.symm])
  have r0 : R y0 = Y := by have := hRs y0 (by simp); simpa using this
  have rb : ∀ i, i ∉ I → R i = fun b => if b = i then (1 : ℝ) else 0 := by
    intro i hi
    have := hRs i (mem_insert_of_mem (mem_compl.2 hi))
    rw [this, if_neg (ny i hi)]
  have hb : ∀ a b, (a ∈ I ↔ b ∈ I) ∨ R a b = 0 := by
    intro a b
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · left; simp [ha, hb]
    · right
      have := hR.row a b
      have hab : a ≠ b := fun e => hb (e ▸ ha)
      rw [rb b hb, if_neg hab] at this
      simpa using this
    · right; rw [rb a ha]
      have hab : b ≠ a := fun e => ha (e ▸ hb)
      simp [hab]
    · left; simp [ha, hb]
  have E := hD.eqs.rotate hR
  have hg : ∀ a, ∀ i j, i ∉ I → j ∉ I → rotf R D.f a i j = ∑ x, R a x * D.f x i j := by
    intro a i j hi hj
    rw [rotf_apply, rb i hi, rb j hj]
    refine sum_congr rfl fun x _ => ?_
    simp [mul_assoc]
  have pg : ∀ a b c, Odd (legs I ![a, b, c]) → rotf R D.f a b c = 0 := by
    intro a b c hh
    exact rot_par (A := ften D.f) (s := 0) hb (fun v hv => pf _ _ _ (by
      have : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
      rw [this]; exact hv)) ![a, b, c] hh
  have E' := E.ein y0 y0
  have L1' := E.L1
  have an := E.anti
  have jac := E.jac
  obtain ⟨g, hgd⟩ : ∃ g, g = rotf R D.f := ⟨_, rfl⟩
  rw [← hgd] at E' an jac
  simp only [← hgd] at hg pg
  have g0 : ∀ i j, i ∉ I → j ∉ I → g y0 i j = 0 := by
    intro i j hi hj; rw [hg y0 i j hi hj, r0]; exact hA i j hi hj
  have gd : ∀ a b, g a b b = 0 := fun a b => by linarith [an a b b]
  -- the ideal `[g₁, g₁]` contains a vector with a component along `y1` or `y2`
  have hE : g y1 i j ≠ 0 ∨ g y2 i j ≠ 0 := by
    by_contra hz
    push Not at hz
    apply hu0
    have z : ∀ a, g a i j = 0 := by
      intro a
      by_cases ha : a ∈ I
      · rcases mI a ha with rfl | rfl | rfl
        exacts [g0 i j hi hj, hz.1, hz.2]
      · exact pg _ _ _ (by rw [lg]; simp only [ha, hi, hj, if_false]; decide)
    have e : ∑ a, R a u0 * g a i j = D.f u0 i j := by
      simp only [hg _ i j hi hj, mul_sum]
      rw [sum_comm]
      have : ∀ x, ∑ a, R a u0 * (R a x * D.f x i j) = (if u0 = x then 1 else 0) * D.f x i j := by
        intro x; rw [← hR.col u0 x, sum_mul]; exact sum_congr rfl fun a _ => by ring
      simp [this]
    rw [← e]; simp [z]
  -- Jacobi: the ideal is in the kernel of `(b, c) ↦ ⟨[b, c], Y⟩`
  have J : ∀ b, b ∈ I → g y1 i j * g y0 y1 b + g y2 i j * g y0 y2 b = 0 := by
    intro b hbI
    have := jac y0 i j b
    rw [sum3] at this
    · have a1 : ∀ u, u ∈ I → g y0 u i = 0 := fun u hu =>
        pg _ _ _ (by rw [lg]; simp only [m0, hu, hi, if_true, if_false]; decide)
      have a2 : ∀ u, u ∈ I → g y0 u j = 0 := fun u hu =>
        pg _ _ _ (by rw [lg]; simp only [m0, hu, hj, if_true, if_false]; decide)
      rw [a1 y0 m0, a1 y1 m1, a1 y2 m2, a2 y0 m0, a2 y1 m1, a2 y2 m2, g0 i j hi hj] at this
      linarith
    · intro u hu
      rw [g0 u i hu hi, g0 u j hu hj,
        pg u i j (by rw [lg]; simp only [hu, hi, hj, if_false]; decide)]
      ring
  have w0 : g y0 y1 y2 = 0 := by
    have J1 := J y1 m1; have J2 := J y2 m2
    rw [gd, an y0 y2 y1] at J1; rw [gd] at J2
    rcases hE with hz | hz
    · refine (mul_eq_zero.1 (?_ : g y1 i j * g y0 y1 y2 = 0)).resolve_left hz; linarith
    · refine (mul_eq_zero.1 (?_ : g y2 i j * g y0 y1 y2 = 0)).resolve_left hz; linarith
  -- `Ric(Y, Y) ≤ 0`
  have S3 : ∑ b, ∑ c, g y0 b c * g y0 b c = 2 * (g y0 y0 y1 ^ 2 + g y0 y0 y2 ^ 2) := by
    have z : ∀ b c, b ∉ I ∨ c ∉ I → g y0 b c = 0 := by
      intro b c hh
      by_cases hb : b ∈ I <;> by_cases hc : c ∈ I
      · tauto
      · exact pg _ _ _ (by rw [lg]; simp only [m0, hb, hc, if_true, if_false]; decide)
      · exact pg _ _ _ (by rw [lg]; simp only [m0, hb, hc, if_true, if_false]; decide)
      · exact g0 b c hb hc
    have e1 : ∑ b, ∑ c, g y0 b c * g y0 b c = ∑ c, g y0 y0 c * g y0 y0 c + ∑ c, g y0 y1 c * g y0 y1 c
        + ∑ c, g y0 y2 c * g y0 y2 c :=
      sum3 (fun b => ∑ c, g y0 b c * g y0 b c) fun b hb => sum_eq_zero fun c _ => by
        rw [z b c (Or.inl hb), zero_mul]
    have e2 : ∀ b, ∑ c, g y0 b c * g y0 b c = g y0 b y0 * g y0 b y0 + g y0 b y1 * g y0 b y1
        + g y0 b y2 * g y0 b y2 := fun b =>
      sum3 (fun c => g y0 b c * g y0 b c) fun c hc => by
        show g y0 b c * g y0 b c = 0
        rw [z b c (Or.inr hc), zero_mul]
    rw [e1, e2, e2, e2]
    rw [gd y0 y0, gd y0 y1, gd y0 y2, an y0 y1 y0, an y0 y2 y0, an y0 y2 y1, w0]; ring
  have S2 : ∑ a, ∑ c, (g a y0 c + g c y0 a) ^ 2 = 2 * ∑ a, ∑ c, g a y0 c * g c y0 a
      + 2 * ∑ a, ∑ c, g a y0 c * g a y0 c := by
    have e : ∑ a, ∑ c, g c y0 a * g c y0 a = ∑ a, ∑ c, g a y0 c * g a y0 c := sum_comm
    calc _ = ∑ a, ∑ c, g c y0 a * g c y0 a + ∑ a, ∑ c, g a y0 c * g a y0 c
          + 2 * ∑ a, ∑ c, g a y0 c * g c y0 a := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
      _ = _ := by rw [e]; ring
  have S1 : 2 * (g y0 y0 y1 ^ 2 + g y0 y0 y2 ^ 2) ≤ ∑ a, ∑ c, (g a y0 c + g c y0 a) ^ 2 := by
    have b0 := le3 (fun a => ∑ c, (g a y0 c + g c y0 a) ^ 2) fun a => sum_nonneg fun c _ => sq_nonneg _
    have b1 := le3 (fun c => (g y0 y0 c + g c y0 y0) ^ 2) fun c => sq_nonneg _
    have b2 := le3 (fun c => (g y1 y0 c + g c y0 y1) ^ 2) fun c => sq_nonneg _
    have b3 := le3 (fun c => (g y2 y0 c + g c y0 y2) ^ 2) fun c => sq_nonneg _
    simp only [gd] at b0 b1 b2 b3
    have c1 := sq_nonneg (g y1 y0 y1 + g y1 y0 y1); have c2 := sq_nonneg (g y1 y0 y2 + g y2 y0 y1)
    have c3 := sq_nonneg (g y2 y0 y1 + g y1 y0 y2); have c4 := sq_nonneg (g y2 y0 y2 + g y2 y0 y2)
    nlinarith
  have rle : ric g y0 y0 ≤ 0 := by
    unfold ric; rw [S3]; linarith
  -- `Ric(Y, Y) ≥ Λ`
  have cS : conj R (fun x y => if x = y then ∑ J, (if x ∈ J then D.t J else 0) else 0) y0 y0 = D.t I := by
    have Sx : ∀ x, ∑ J, (if x ∈ J then D.t J else 0) = if x ∈ I then D.t I else 0 := fun x =>
      sum_eq_single I (fun J _ hJ => by rw [h J hJ, ite_self]) (by simp)
    unfold conj
    have : ∀ a b, R y0 a * R y0 b * (if a = b then ∑ J, (if a ∈ J then D.t J else 0) else 0)
        = if a = b then Y a ^ 2 * D.t I else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, if_pos rfl, Sx, r0]
        by_cases ha : a ∈ I
        · rw [if_pos ha]; ring
        · rw [if_neg ha, h0 a ha]; ring
      · rw [if_neg hab, if_neg hab, mul_zero]
    simp only [this, sum_ite_eq, mem_univ, if_true]
    rw [← sum_mul, hY, one_mul]
  rw [cS, if_pos rfl, T] at E'
  rw [T] at L1'
  have p1 := cip_self_nonneg (rot R D.H) y0
  have p2 : 0 ≤ ∑ m ∈ range 6, cip (rot R (D.F (m + 1))) (rot R (D.F (m + 1))) y0 y0 :=
    sum_nonneg fun m _ => cip_self_nonneg _ _
  linarith

end QGdS
#print axioms QGdS.o6_full
