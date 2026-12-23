import QGdSBasic

/-! # Which source sets contribute, and the trace relations (p6), (p5) -/

namespace QGdS
open Finset

variable {n : ℕ} {D : Config n}

namespace Config.Core

theorem eps_ne (hD : D.Core) (I) : D.ε I ≠ 0 := by
  intro h; have := hD.sign I; rw [h] at this; norm_num at this

/-- A set contributes only if the left side of its Bianchi identity is non-zero on `vol_⊥`. -/
theorem t_zero (hD : D.Core) {I : Finset (Fin n)} {k : ℕ} (h : (Iᶜ).card = k)
    (hs : D.src k ((Iᶜ).orderEmbOfFin h) = 0) : D.t I = 0 := by
  rw [src_at] at hs; exact (mul_eq_zero.1 hs).resolve_left (hD.eps_ne I)

theorem t_sq (hD : D.Core) {I : Finset (Fin n)} {k : ℕ} (h : (Iᶜ).card = k) :
    D.t I ^ 2 = D.src k ((Iᶜ).orderEmbOfFin h) ^ 2 := by
  rw [src_at, mul_pow, hD.sign, one_mul]

theorem card_le (I : Finset (Fin n)) : (Iᶜ).card ≤ n := by simpa using card_le_univ Iᶜ

/-- In type IIA only 6-branes and 4-branes contribute. -/
theorem iia_t (hD : D.Core) (hn : n ≤ 6) (hA : ∀ q, Odd q → D.F q = 0) (I : Finset (Fin n))
    (h3 : (Iᶜ).card ≠ 3) (h5 : (Iᶜ).card ≠ 5) : D.t I = 0 := by
  have hc := card_le I
  obtain ⟨k, hk⟩ : ∃ k, (Iᶜ).card = k := ⟨_, rfl⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · have : I = univ := by simpa using hk
    rw [this]; exact hD.t9
  · exact hD.t_zero hk (hD.bi0 _).symm
  · exact hD.t_zero hk (by rw [← hD.bi1, hA 1 (by decide)]; simp)
  · exact hD.t_zero hk (by rw [← hD.bi3, hA 1 (by decide), hA 3 (by decide)]; simp)
  · exact hD.t_zero hk (by rw [← hD.bi5, hA 5 (by decide), hA 3 (by decide)]; simp)

/-- In type IIB only 7-, 5- and 3-branes contribute. -/
theorem iib_t (hD : D.Core) (hn : n ≤ 6) (hB : ∀ q, Even q → D.F q = 0) (I : Finset (Fin n))
    (h2 : (Iᶜ).card ≠ 2) (h4 : (Iᶜ).card ≠ 4) (h6 : (Iᶜ).card ≠ 6) : D.t I = 0 := by
  have hc := card_le I
  obtain ⟨k, hk⟩ : ∃ k, (Iᶜ).card = k := ⟨_, rfl⟩
  have : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · have : I = univ := by simpa using hk
    rw [this]; exact hD.t9
  · exact hD.t_zero hk (hD.bi0 _).symm
  · exact hD.t_zero hk (by rw [← hD.bi2, hB 2 (by decide), hB 0 (by decide)]; simp)
  · exact hD.t_zero hk (by rw [← hD.bi4, hB 4 (by decide), hB 2 (by decide)]; simp)

/-- `∑_I (p_I - 3) t_I` when all contributing sets have the same dimension. -/
theorem weight_sum {c : ℕ} (h : ∀ I : Finset (Fin n), (Iᶜ).card ≠ c → D.t I = 0) :
    ∑ I, (6 - ((Iᶜ).card : ℝ)) * D.t I = (6 - (c : ℝ)) * ∑ I, D.t I := by
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  by_cases hI : (Iᶜ).card = c
  · rw [hI]
  · rw [h I hI]; simp

/-- Equation (p6): only 6-branes contribute. -/
theorem p6 (hD : D.Core) (hA : ∀ q, Odd q → D.F q = 0)
    (h : ∀ I : Finset (Fin n), (Iᶜ).card ≠ 3 → D.t I = 0) :
    ∑ I, D.t I = 10 * D.Λ + nsq D.H + nsq (D.F 2) + 2 * nsq (D.F 4) + 3 * nsq (D.F 6) ∧
    nsq (D.F 0) = 6 * D.Λ + nsq D.H + nsq (D.F 4) + 2 * nsq (D.F 6) ∧
    D.F2 = nsq (D.F 0) + nsq (D.F 2) + nsq (D.F 4) + nsq (D.F 6) := by
  have h1 := hD.L1; have h2 := hD.L2
  rw [weight_sum h] at h2
  unfold Config.F2 at *
  simp only [sum_range_succ, sum_range_zero, hA 1 (by decide), hA 3 (by decide), hA 5 (by decide),
    nsq_zero] at *
  push_cast at *
  refine ⟨by linarith, by linarith, by ring⟩

/-- Parity of `F_q` under the projection of a set with `#Iᶜ = c`; `s` has the parity of the form. -/
theorem parF (hD : D.Core) {I : Finset (Fin n)} (hO : D.O I) {c : ℕ} (hc : (Iᶜ).card = c)
    (q s : ℕ) (j z : ℤ) (hj : (q : ℤ) = c - 1 - 2 * j) (hs : (c : ℤ) + j = s + 2 * z) :
    ∀ v, Odd (legs I v + s) → D.F q v = 0 := by
  intro v hv
  apply hD.projF I hO q v j (by rw [hc]; exact hj)
  rw [hc]; obtain ⟨w, hw⟩ := hv
  exact ⟨w + z, by have : ((legs I v + s : ℕ) : ℤ) = 2 * w + 1 := by exact_mod_cast hw
                   push_cast at this; omega⟩

theorem parH (hD : D.Core) {I : Finset (Fin n)} (hO : D.O I) :
    ∀ v, Odd (legs I v + 1) → D.H v = 0 := by
  intro v hv; apply hD.projH I hO; rw [Nat.odd_iff] at hv; rw [Nat.even_iff]; omega

end Config.Core
end QGdS
