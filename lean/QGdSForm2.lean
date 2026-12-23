import QGdSOsix
import QGdSFourC

/-! # Component formulas for `p = 6`: products of two-forms, inner product of four-forms with two transverse legs -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {n m : ℕ}

theorem wedge_two_two {A B : Ten n 2} (hA : Alt A) (hB : Alt B) (a b c e : Fin n) :
    wedge A B ![a, b, c, e] = A ![a, b] * B ![c, e] - A ![a, c] * B ![b, e] + A ![a, e] * B ![b, c]
      + A ![b, c] * B ![a, e] - A ![b, e] * B ![a, c] + A ![c, e] * B ![a, b] := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 4, T = fun w => A (w ∘ Fin.castAdd 2) * B (w ∘ Fin.natAdd 2) := ⟨_, rfl⟩
  have s : ∀ a b c e, T ![a, b, c, e] = A ![a, b] * B ![c, e] := by
    intro a b c e
    rw [hT]
    exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
      (congrArg B (funext fun i => by fin_cases i <;> rfl))
  have h : wedge A B ![a, b, c, e]
      = 1 / (((Nat.factorial 2 : ℕ) : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ)) * asym T ![a, b, c, e] := by
    rw [hT]; rfl
  rw [h, asym_four T]
  · simp only [s, Nat.factorial]; push_cast; ring
  · intro a b c e; rw [s, s, hA.two a b]; ring
  · intro a b c e; rw [s, s, hB.two c e]; ring

theorem ip_legs {A B : Ten n (m + 1)} (hA : Alt A) (hB : Alt B) (I : Finset (Fin n)) (l : ℕ)
    (h : ∀ v, B v ≠ 0 → legs I v = l) : ∑ x ∈ Iᶜ, cip A B x x = l * ip A B := by
  have a1 := leg_count (A := fun v => A v + B v) (fun v σ => by show A _ + B _ = _; rw [hA, hB]; ring) I
  have a2 := leg_count (A := fun v => A v - B v) (fun v σ => by show A _ - B _ = _; rw [hA, hB]; ring) I
  have a3 : ∑ v, (legs I v : ℝ) * (A v + B v) ^ 2 - ∑ v, (legs I v : ℝ) * (A v - B v) ^ 2
      = 4 * (l * ∑ v, A v * B v) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : B v = 0
    · rw [hv]; ring
    · rw [h v hv]; ring
  have a4 : ∀ x, cip (fun v => A v + B v) (fun v => A v + B v) x x
      - cip (fun v => A v - B v) (fun v => A v - B v) x x = 4 * cip A B x x := by
    intro x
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
  have a5 : ∑ x ∈ Iᶜ, cip (fun v => A v + B v) (fun v => A v + B v) x x
      - ∑ x ∈ Iᶜ, cip (fun v => A v - B v) (fun v => A v - B v) x x = 4 * ∑ x ∈ Iᶜ, cip A B x x := by
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun x _ => a4 x
  have h3 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have a6 : ((m + 1).factorial : ℝ) * ∑ x ∈ Iᶜ, cip A B x x = l * ∑ v, A v * B v := by
    linear_combination (1 / 4) * a3 - (1 / 4) * a1 + (1 / 4) * a2 - ((m + 1).factorial : ℝ) / 4 * a5
  unfold ip
  rw [mul_left_comm, ← a6, ← mul_assoc, one_div_mul_cancel h3, one_mul]

theorem cip3' (A B : Ten n 3) (x y) :
    cip A B x y = 1 / 2 * ∑ a, ∑ b, A ![x, a, b] * B ![y, a, b] := by
  unfold cip; simp only [sum_cons (q := 1), sum_cons (q := 0)]; simp; rfl

/-- Four-forms on `g₁ = ⟨e_0, e_1, e_2⟩`, `g₀ = ⟨e_3, e_4, e_5⟩`; `G` has two legs along `g₁`. -/
theorem ip_four {A G : Ten 6 4} (hA : Alt A) (hG : Alt G)
    (h : ∀ v, G v ≠ 0 → legs ({3, 4, 5} : Finset (Fin 6)) v = 2) :
    ip A G = A ![0, 1, 3, 4] * G ![0, 1, 3, 4] + A ![0, 1, 3, 5] * G ![0, 1, 3, 5]
      + A ![0, 1, 4, 5] * G ![0, 1, 4, 5] + A ![0, 2, 3, 4] * G ![0, 2, 3, 4]
      + A ![0, 2, 3, 5] * G ![0, 2, 3, 5] + A ![0, 2, 4, 5] * G ![0, 2, 4, 5]
      + A ![1, 2, 3, 4] * G ![1, 2, 3, 4] + A ![1, 2, 3, 5] * G ![1, 2, 3, 5]
      + A ![1, 2, 4, 5] * G ![1, 2, 4, 5] := by
  have S : ∀ g : Fin 6 → ℝ, ∑ x ∈ ({3, 4, 5} : Finset (Fin 6))ᶜ, g x = g 0 + g 1 + g 2 := by
    intro g
    rw [show (({3, 4, 5} : Finset (Fin 6))ᶜ) = {0, 1, 2} from by decide, sum_insert (by decide),
      sum_insert (by decide), sum_singleton]; ring
  have k1 := ip_legs hA hG {3, 4, 5} 2 h
  have k2 : ∀ x : Fin 6, x ∉ ({3, 4, 5} : Finset (Fin 6)) → cip A G x x
      = ∑ y ∈ ({3, 4, 5} : Finset (Fin 6))ᶜ, 1 / 2 * ∑ a, ∑ b, A ![x, y, a, b] * G ![x, y, a, b] := by
    intro x hx
    have := ip_legs (hA.contract x) (hG.contract x) {3, 4, 5} 1 (fun v hv => by
      have := h _ hv
      rw [legs_cons, if_neg hx] at this; omega)
    rw [show cip A G x x = ip (fun u : Fin 3 → Fin 6 => A (Fin.cons x u)) (fun u => G (Fin.cons x u)) from rfl]
    rw [Nat.cast_one, one_mul] at this
    rw [← this]
    refine sum_congr rfl fun y _ => ?_
    rw [cip3']; rfl
  have z : ∀ x y a b : Fin 6, x ∉ ({3, 4, 5} : Finset (Fin 6)) → y ∉ ({3, 4, 5} : Finset (Fin 6)) →
      (a ∉ ({3, 4, 5} : Finset (Fin 6)) ∨ b ∉ ({3, 4, 5} : Finset (Fin 6))) → G ![x, y, a, b] = 0 := by
    intro x y a b hx hy hab
    by_contra h0
    have := h _ h0
    have lg : legs ({3, 4, 5} : Finset (Fin 6)) ![x, y, a, b]
        = (if x ∈ ({3, 4, 5} : Finset (Fin 6)) then 0 else 1) + (if y ∈ ({3, 4, 5} : Finset (Fin 6)) then 0 else 1)
          + (if a ∈ ({3, 4, 5} : Finset (Fin 6)) then 0 else 1) + (if b ∈ ({3, 4, 5} : Finset (Fin 6)) then 0 else 1) := by
      unfold legs; rw [Fin.sum_univ_four]; rfl
    rw [lg, if_neg hx, if_neg hy] at this
    rcases hab with hh | hh <;> rw [if_neg hh] at this <;> omega
  have s1 : ∀ {X : Ten 6 4}, Alt X → ∀ x y a b, X ![x, y, a, b] = -X ![y, x, a, b] := by
    intro X hX x y a b
    rw [← hX.swap ![y, x, a, b] (i := 0) (j := 1) (by decide)]
    congr 1; funext k; fin_cases k <;> rfl
  have s2 : ∀ {X : Ten 6 4}, Alt X → ∀ x y a b, X ![x, y, a, b] = -X ![x, y, b, a] := by
    intro X hX x y a b
    rw [← hX.swap ![x, y, b, a] (i := 2) (j := 3) (by decide)]
    congr 1; funext k; fin_cases k <;> rfl
  have d1 : ∀ x a b, G ![x, x, a, b] = 0 := fun x a b => by linarith [s1 hG x x a b]
  have d2 : ∀ x y a, G ![x, y, a, a] = 0 := fun x y a => by linarith [s2 hG x y a a]
  have k3 : ∀ x y : Fin 6, x ∉ ({3, 4, 5} : Finset (Fin 6)) → y ∉ ({3, 4, 5} : Finset (Fin 6)) →
      1 / 2 * ∑ a, ∑ b, A ![x, y, a, b] * G ![x, y, a, b] = A ![x, y, 3, 4] * G ![x, y, 3, 4]
        + A ![x, y, 3, 5] * G ![x, y, 3, 5] + A ![x, y, 4, 5] * G ![x, y, 4, 5] := by
    intro x y hx hy
    have z1 : ∀ b, G ![x, y, 0, b] = 0 := fun b => z x y 0 b hx hy (Or.inl (by decide))
    have z2 : ∀ b, G ![x, y, 1, b] = 0 := fun b => z x y 1 b hx hy (Or.inl (by decide))
    have z3 : ∀ b, G ![x, y, 2, b] = 0 := fun b => z x y 2 b hx hy (Or.inl (by decide))
    have z4 : ∀ b, G ![x, y, b, 0] = 0 := fun b => z x y b 0 hx hy (Or.inr (by decide))
    have z5 : ∀ b, G ![x, y, b, 1] = 0 := fun b => z x y b 1 hx hy (Or.inr (by decide))
    have z6 : ∀ b, G ![x, y, b, 2] = 0 := fun b => z x y b 2 hx hy (Or.inr (by decide))
    simp only [Fin.sum_univ_six, z1, z2, z3, z4, z5, z6, d2, mul_zero, zero_add, add_zero]
    rw [s2 hA x y 4 3, s2 hG x y 4 3, s2 hA x y 5 3, s2 hG x y 5 3, s2 hA x y 5 4, s2 hG x y 5 4]
    ring
  have m0 : (0 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6)) := by decide
  have m1 : (1 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6)) := by decide
  have m2 : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6)) := by decide
  rw [S, k2 0 m0, k2 1 m1, k2 2 m2, S, S, S, k3 0 0 m0 m0, k3 0 1 m0 m1, k3 0 2 m0 m2, k3 1 0 m1 m0,
    k3 1 1 m1 m1, k3 1 2 m1 m2, k3 2 0 m2 m0, k3 2 1 m2 m1, k3 2 2 m2 m2] at k1
  simp only [d1, mul_zero, s1 hA 1 0, s1 hG 1 0, s1 hA 2 0, s1 hG 2 0, s1 hA 2 1, s1 hG 2 1] at k1
  push_cast at k1
  linear_combination (-(1 / 2)) * k1

end QGdS
#print axioms QGdS.wedge_two_two
#print axioms QGdS.ip_four
