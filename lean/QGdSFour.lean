import QGdSFourC

/-! # Theorem 1 for `p = 4`: no solution with `d = 4`, `Λ > 0` and one set of O4-planes/D4-branes -/

namespace QGdS
open Finset

theorem Config.IsSolution.sys4 {D : Config 6} (hD : D.IsSolution) {k : Fin 6}
    (h : ∀ J, J ≠ {k} → D.t J = 0) (hL : 0 < D.Λ) :
    Sys4 k D.f D.H D.F D.src D.Λ (D.t {k}) := by
  have hc : (({k} : Finset (Fin 6))ᶜ).card = 5 := by rw [card_compl]; simp
  have T : ∑ I, D.t I = D.t {k} := sum_eq_single _ (fun J _ hJ => h J hJ) (by simp)
  have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
  have h1 := hD.L1
  rw [T] at h1
  have ht : 0 < D.t {k} := by linarith
  have hO : D.O {k} := by by_contra h'; linarith [hD.dbrane _ h']
  have hA : ∀ q, Odd q → D.F q = 0 := by
    rcases hD.type with hA | hB
    · exact hA
    · have := hD.toCore.iib_t (by norm_num) hB {k} (by omega) (by omega) (by omega)
      linarith
  refine ⟨?_, ?_, hD.projf _ hO, hD.toCore.parH hO, hD.toCore.parF hO hc 2 0 1 3 (by norm_num) (by norm_num),
    hD.toCore.parF hO hc 4 1 0 2 (by norm_num) (by norm_num), ?_, ?_, hA⟩
  · have e := hD.eqs
    have U : ∑ I, (6 - ((Iᶜ).card : ℝ)) * D.t I = D.t {k} := by
      rw [sum_eq_single {k} (fun J _ hJ => by rw [h J hJ, mul_zero]) (by simp), hc]; norm_num
    rw [T, U] at e
    convert e using 1
    funext x y
    have S : ∀ x, ∑ I, (if x ∈ I then D.t I else 0) = if x = k then D.t {k} else 0 := by
      intro x
      rw [sum_eq_single {k} (fun J _ hJ => by rw [h J hJ, ite_self]) (by simp)]; simp
    rw [S]
    by_cases hx : x = k <;> by_cases hy : y = k
    · simp [hx, hy]
    · have : k ≠ y := fun e => hy e.symm
      simp [hx, hy, this]
    · simp [hx, hy]
    · simp [hx]
  · intro v
    show ∑ I, D.ε I * D.t I * perpVol I 3 v = 0
    refine sum_eq_zero fun J _ => ?_
    by_cases hJ : J = {k}
    · rw [hJ]; unfold perpVol; rw [dif_neg (by omega), mul_zero]
    · rw [h J hJ]; ring
  · funext v
    exact hD.toCore.parF hO hc 0 1 2 3 (by norm_num) (by norm_num) v (by simp [legs])
  · funext v
    by_cases hv : Function.Injective v
    · apply hD.toCore.parF hO hc 6 0 (-1) 2 (by norm_num) (by norm_num)
      have hb := hv.bijective_of_finite
      rw [legs_single, hb.sum_comp (fun x => if x = k then 0 else 1)]
      clear * -; revert k; decide
    · simp only [Function.Injective, not_forall] at hv
      obtain ⟨a, b, h, hab⟩ := hv
      exact (hD.altF 6).eq_zero hab h

/-- **Theorem 1, `p = 4`.** Type II supergravity on a six-dimensional group manifold with constant
fluxes and smeared sources that form one set of O4-planes and D4-branes (along the single internal
direction in `I`): there is no solution with `d = 4` and `Λ > 0`. -/
theorem no_deSitter_O4 {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 1)
    (h : ∀ J, J ≠ I → D.t J = 0) : ¬ 0 < D.Λ := by
  intro hL
  obtain ⟨k, rfl⟩ := card_eq_one.1 hI
  have hc : (({k} : Finset (Fin 6))ᶜ).card = 5 := by rw [card_compl]; simp
  have s := hD.sys4 h hL
  have N := s.N_ne hL ⟨_, (({k} : Finset (Fin 6))ᶜ.orderEmbOfFin hc).injective, (hD.toCore.t_sq hc).symm⟩
  have tr : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {R : Fin 6 → Fin 6 → ℝ} {k : Fin 6}, Orth R →
      (∀ b, R 0 b = if b = k then 1 else 0) → (∃ a b, f a k b ≠ 0) → ∃ a b, rotf R f a 0 b ≠ 0 := by
    intro f R k hR hk hN
    by_contra h'; push Not at h'
    obtain ⟨a, b, hab⟩ := hN
    exact hab (ne_rotate hR hk h' a b)
  obtain ⟨R, hR, hk⟩ := exists_orth ({0} : Finset (Fin 6)) (fun _ b => if b = k then (1 : ℝ) else 0)
    (by intro i hi j hj; rw [mem_singleton] at hi hj; subst hi hj; simp)
  have hk0 : ∀ b, R 0 b = if b = k then 1 else 0 := fun b => by rw [hk 0 (by simp)]
  have s0 := s.rotate hR (k' := 0) hk0
  have N0 := tr hR hk0 N
  obtain ⟨R1, hR1, e1, h1⟩ := s0.exists_nf1 hL N0
  have h1' : ∀ b, R1 0 b = if b = 0 then 1 else 0 := fun b => by rw [e1]; rfl
  have s1 := s0.rotate hR1 (k' := 0) h1'
  have N1 := tr hR1 h1' N0
  obtain ⟨R2, hR2, e2, h2, w23, w34, w35⟩ := s1.exists_nf2 h1 hL
  have h2' : ∀ b, R2 0 b = if b = 0 then 1 else 0 := fun b => by rw [e2]; rfl
  have s2 := s1.rotate hR2 (k' := 0) h2'
  have N2 := tr hR2 h2' N1
  obtain ⟨c1, c2⟩ := s2.N_col h2 hL w23 w34 w35
  obtain ⟨R3, hR3, e3, n1, n2, n3⟩ := s2.exists_nf3 h2 N2 c1 c2
  have h3' : ∀ b, R3 0 b = if b = 0 then 1 else 0 := fun b => by rw [e3]; rfl
  exact (s2.rotate hR3 (k' := 0) h3').final hL n1 n2 n3

end QGdS
#print axioms QGdS.no_deSitter_O4
