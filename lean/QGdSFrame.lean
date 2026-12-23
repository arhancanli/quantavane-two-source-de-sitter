import QGdSRot
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-! # Existence of adapted orthonormal frames -/

namespace QGdS
open Finset

variable {n : ℕ}

/-- Fewer linear forms than variables have a common non-trivial zero (elimination). -/
theorem exists_zero : ∀ (k n : ℕ), k < n → ∀ v : Fin k → Fin n → ℝ,
    ∃ x : Fin n → ℝ, (∃ a, x a ≠ 0) ∧ ∀ i, ∑ a, v i a * x a = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn v
    exact ⟨fun _ => 1, ⟨⟨0, hn⟩, one_ne_zero⟩, fun i => i.elim0⟩
  | succ k ih =>
    intro n hn v
    by_cases h : ∀ a, v 0 a = 0
    · obtain ⟨x, hx, hv⟩ := ih n (by omega) (fun i => v i.succ)
      exact ⟨x, hx, fun i => by refine Fin.cases ?_ (fun j => hv j) i; simp [h]⟩
    · push Not at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨y, ⟨a, ha⟩, hy⟩ := ih m (by omega)
        (fun i b => v i.succ (c.succAbove b) - v i.succ c / v 0 c * v 0 (c.succAbove b))
      refine ⟨c.insertNth (-(∑ b, v 0 (c.succAbove b) * y b) / v 0 c) y, ⟨c.succAbove a, by simpa⟩,
        fun i => ?_⟩
      rw [Fin.sum_univ_succAbove _ c]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      refine Fin.cases ?_ (fun j => ?_) i
      · field_simp; ring
      · have h1 := hy j
        simp only [sub_mul, sum_sub_distrib, mul_assoc] at h1
        rw [← mul_sum] at h1
        have : v j.succ c * (-(∑ b, v 0 (c.succAbove b) * y b) / v 0 c)
          = -(v j.succ c / v 0 c * ∑ b, v 0 (c.succAbove b) * y b) := by ring
        rw [this]; linarith

/-- Fewer than `n` linear conditions on `ℝⁿ` have a common unit solution. -/
theorem exists_unit_perp {k : ℕ} (hk : k < n) (v : Fin k → Fin n → ℝ) :
    ∃ x : Fin n → ℝ, ∑ a, x a ^ 2 = 1 ∧ ∀ i, ∑ a, v i a * x a = 0 := by
  obtain ⟨x, ⟨a, ha⟩, hx'⟩ := exists_zero k n hk v
  have hs : 0 < ∑ a, x a ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, mem_univ _, by positivity⟩
  refine ⟨fun a => x a / Real.sqrt (∑ a, x a ^ 2), ?_, fun i => ?_⟩
  · simp_rw [div_pow, Real.sq_sqrt hs.le]; rw [← Finset.sum_div, div_self hs.ne']
  · simp_rw [mul_div_assoc']; rw [← Finset.sum_div, hx' i, zero_div]

theorem extend_frame (k : ℕ) : ∀ (s : Finset (Fin n)) (v : Fin n → Fin n → ℝ), (sᶜ).card = k →
    (∀ i ∈ s, ∀ j ∈ s, ∑ a, v i a * v j a = if i = j then 1 else 0) →
    ∃ R : Fin n → Fin n → ℝ, (∀ i j, ∑ a, R i a * R j a = if i = j then 1 else 0) ∧
      ∀ i ∈ s, R i = v i := by
  induction k with
  | zero =>
    intro s v hs h
    have : s = univ := by simpa using hs
    subst this
    exact ⟨v, fun i j => h i (mem_univ _) j (mem_univ _), fun _ _ => rfl⟩
  | succ k ih =>
    intro s v hs h
    obtain ⟨i, hi⟩ : (sᶜ).Nonempty := card_pos.1 (by omega)
    have his : i ∉ s := mem_compl.1 hi
    have hc : s.card < n := by
      have := card_compl s; rw [Fintype.card_fin] at this; omega
    obtain ⟨x, hx, hp'⟩ := exists_unit_perp hc (fun j => v (s.orderEmbOfFin rfl j))
    have hp : ∀ j ∈ s, ∑ a, v j a * x a = 0 := by
      intro j hj
      have : j ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hj
      obtain ⟨l, rfl⟩ := this
      exact hp' l
    have hne : ∀ j ∈ s, j ≠ i := fun j hj e => his (e ▸ hj)
    obtain ⟨R, hR, hRs⟩ := ih (insert i s) (Function.update v i x)
      (by rw [compl_insert, card_erase_of_mem hi, hs]; rfl) (by
        intro a ha b hb
        rcases mem_insert.1 ha with ha | ha <;> rcases mem_insert.1 hb with hb | hb
        · rw [ha, hb]; simp [← sq, hx]
        · rw [ha, Function.update_self, Function.update_of_ne (hne b hb), if_neg (hne b hb).symm,
            ← hp b hb]
          exact sum_congr rfl fun _ _ => mul_comm _ _
        · rw [hb, Function.update_self, Function.update_of_ne (hne a ha), if_neg (hne a ha)]
          exact hp a ha
        · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)]
          exact h a ha b hb)
    exact ⟨R, hR, fun j hj => by
      rw [hRs j (mem_insert_of_mem hj), Function.update_of_ne (hne j hj)]⟩

/-- Orthonormal vectors `v i`, `i ∈ s`, extend to an orthonormal frame. -/
theorem exists_orth (s : Finset (Fin n)) (v : Fin n → Fin n → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∑ a, v i a * v j a = if i = j then 1 else 0) :
    ∃ R : Fin n → Fin n → ℝ, Orth R ∧ ∀ i ∈ s, R i = v i := by
  obtain ⟨R, r, hRs⟩ := extend_frame _ s v rfl h
  refine ⟨R, ⟨fun x y => ?_, r⟩, hRs⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of R
  have h1 : M * M.transpose = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]; exact r i j
  have h3 : M.det * M.transpose.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  have h4 : M.transpose * M = 1 := by
    have e : M.adjugate = M.det • M.transpose := by
      rw [← Matrix.mul_one M.adjugate, ← h1, ← Matrix.mul_assoc, Matrix.adjugate_mul,
        Matrix.smul_mul, Matrix.one_mul]
    have := Matrix.adjugate_mul M
    rw [e, Matrix.smul_mul] at this
    exact smul_right_injective _ (left_ne_zero_of_mul_eq_one h3) this
  have h2 := congrFun (congrFun h4 x) y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h2
  exact h2

end QGdS
