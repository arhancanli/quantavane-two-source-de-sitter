import QGdSA5A
import QGdSOsix

/-! # Frames adapted to several coordinate planes -/

namespace QGdS
open Finset
variable {n q : ℕ}

/-- An orthonormal frame whose vectors `e_i`, `i ∈ s`, are the old frame vectors `e_(g i)`. -/
theorem exists_frame (g : Fin n → Fin n) (s : Finset (Fin n)) (hg : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j) :
    ∃ R : Fin n → Fin n → ℝ, Orth R ∧ ∀ I ⊆ s, ∀ a b, (a ∈ I ↔ b ∈ I.image g) ∨ R a b = 0 := by
  obtain ⟨R, hR, hk⟩ := exists_orth s (fun a b => if b = g a then (1 : ℝ) else 0) (by
    intro i hi j hj
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    by_cases h : i = j
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun e => h (hg i hi j hj e.symm).symm.symm])
  refine ⟨R, hR, fun I hI a b => ?_⟩
  by_cases ha : a ∈ s
  · by_cases hb : b = g a
    · left
      rw [hb, mem_image]
      exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨c, hc, e⟩ => by rwa [← hg c (hI hc) a ha e]⟩
    · right; rw [hk a ha]; exact if_neg hb
  · by_cases hb : b ∈ I.image g
    · right
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
      have h := hR.row a c
      rw [if_neg fun e => ha (by rw [e]; exact hI hc)] at h
      rw [hk c (hI hc)] at h
      simpa using h
    · left; exact ⟨fun h => absurd (hI h) ha, fun h => absurd h hb⟩

/-- Block condition for the function that is constant on two disjoint sets. -/
theorem two_blocks {R : Fin n → Fin n → ℝ} {I I' K K' : Finset (Fin n)} (h : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0)
    (h' : ∀ a b, (a ∈ K' ↔ b ∈ K) ∨ R a b = 0) (s t : ℝ) (a b) : R a b = 0 ∨
    ((if a ∈ I' then s else 0) + (if a ∈ K' then t else 0)) = ((if b ∈ I then s else 0) + (if b ∈ K then t else 0)) := by
  rcases h a b with h | h
  · rcases h' a b with h' | h'
    · right; simp only [h, h']
    · left; exact h'
  · left; exact h

theorem rotf_par {I I' : Finset (Fin n)} {R : Fin n → Fin n → ℝ} (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0)
    {f : Fin n → Fin n → Fin n → ℝ} (pf : ∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0) (a b c)
    (h : Odd (legs I' ![a, b, c])) : rotf R f a b c = 0 :=
  rot_par (A := ften f) (s := 0) hb (fun v hv => pf _ _ _ (by
    have : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
    rw [this]; exact hv)) ![a, b, c] h

/-- A tensor that vanishes on all index tuples that meet `I` keeps this property. -/
theorem rot_meet {I I' : Finset (Fin n)} {R : Fin n → Fin n → ℝ} (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0)
    {A : Ten n q} (hA : ∀ v, (∃ i, v i ∈ I) → A v = 0) (v) (hv : ∃ i, v i ∈ I') : rot R A v = 0 := by
  obtain ⟨i, hi⟩ := hv
  unfold rot
  refine sum_eq_zero fun w _ => ?_
  rcases hb (v i) (w i) with h | h
  · rw [hA w ⟨i, h.1 hi⟩, mul_zero]
  · rw [prod_eq_zero (mem_univ i) h, zero_mul]

theorem rot_meet2 {I I' K K' : Finset (Fin n)} {R : Fin n → Fin n → ℝ} (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0)
    (hb' : ∀ a b, (a ∈ K' ↔ b ∈ K) ∨ R a b = 0) {A : Ten n q} (hA : ∀ v, (∃ i, v i ∈ I) → (∃ i, v i ∈ K) → A v = 0) (v)
    (hv : ∃ i, v i ∈ I') (hv' : ∃ i, v i ∈ K') : rot R A v = 0 := by
  obtain ⟨i, hi⟩ := hv; obtain ⟨j, hj⟩ := hv'
  unfold rot
  refine sum_eq_zero fun w _ => ?_
  rcases hb (v i) (w i) with h | h
  · rcases hb' (v j) (w j) with h' | h'
    · rw [hA w ⟨i, h.1 hi⟩ ⟨j, h'.1 hj⟩, mul_zero]
    · rw [prod_eq_zero (mem_univ j) h', zero_mul]
  · rw [prod_eq_zero (mem_univ i) h, zero_mul]

theorem pv_leg (I : Finset (Fin n)) (k : ℕ) {v : Fin k → Fin n} (h : ∃ i, v i ∈ I) : perpVol I k v = 0 := by
  obtain ⟨i, hi⟩ := h; exact Torus.pv_zero hi

end QGdS
