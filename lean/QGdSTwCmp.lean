import QGdSToDiff
import QGdSDualB

/-! # Type IIB on a six-dimensional group: forms of degree 1 and 5, and the flux equations from their components -/

namespace QGdSTw
open Finset QGdS QGdSTo
set_option maxHeartbeats 1000000

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F1 : Ten 6 1} {F3 : Ten 6 3} {F5 : Ten 6 5}

/-! ## Components of `frm` with an integer sign -/

theorem frm1z (c : ℕ → ℝ) (a : Fin 6) : frm c 1 ![a] = c (2 ^ (a : ℕ)) := by
  have h : vs ![a] = 1 := by unfold vs; rw [Matrix.det_vandermonde]; simp
  have h' : mask ![a] = 2 ^ (a : ℕ) := by simp [mask]
  unfold frm; rw [h, h']; simp

theorem frm2z (c : ℕ → ℝ) (a b : Fin 6) : frm c 2 ![a, b] = (s2 a b : ℝ) * c (2 ^ (a : ℕ) + 2 ^ (b : ℕ)) := by
  rw [frm_two]; unfold e2; rw [sz_eq (s2_cases _ _)]

theorem frm3z (c : ℕ → ℝ) (a b d : Fin 6) : frm c 3 ![a, b, d]
    = ((s2 a b * s2 a d * s2 b d : ℤ) : ℝ) * c (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ)) := by
  rw [frm_three]; unfold e3
  rw [sz_eq (tri_mul (tri_mul (s2_cases _ _) (s2_cases _ _)) (s2_cases _ _))]

theorem frm5z (c : ℕ → ℝ) (a b d e g : Fin 6) : frm c 5 ![a, b, d, e, g]
    = ((s2 a b * s2 a d * s2 a e * s2 a g * (s2 b d * s2 b e * s2 b g) * (s2 d e * s2 d g) * s2 e g : ℤ) : ℝ)
      * c (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (g : ℕ)) := by
  have h : vs ![a, b, d, e, g]
      = s2 a b * s2 a d * s2 a e * s2 a g * (s2 b d * s2 b e * s2 b g) * (s2 d e * s2 d g) * s2 e g := by
    unfold vs
    rw [Matrix.det_vandermonde]
    simp only [← s2_eq, ← Int.sign_mul]
    congr 1
    simp [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]; ring
  have h' : mask ![a, b, d, e, g] = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (g : ℕ) := by
    simp [mask, Fin.sum_univ_succ]; ring
  unfold frm; rw [h, h']

/-! ## Five-forms -/

theorem ip5s {A B : Ten 6 5} (hA : Alt A) (hB : Alt B) : ip A B = ∑ i, A (W5 i) * B (W5 i) :=
  ip_list W5 mono5 (by decide +kernel) al5 hA hB

theorem cip5s {A B : Ten 6 5} (hA : Alt A) (hB : Alt B) (x y : Fin 6) :
    cip A B x y = ∑ i, A (Fin.cons x (W4 i)) * B (Fin.cons y (W4 i)) :=
  ip4s (A := fun u : Fin 4 → Fin 6 => A (Fin.cons x u)) (B := fun u : Fin 4 → Fin 6 => B (Fin.cons y u))
    (hA.contract x) (hB.contract y)

theorem dext_five (hf : ∀ a b c, f a b c = -f a c b) {A : Ten 6 5} (hA : Alt A) (a b c d e g : Fin 6) :
    dext f A ![a, b, c, d, e, g] = -∑ u, (f u a b * A ![u, c, d, e, g] - f u a c * A ![u, b, d, e, g]
      + f u a d * A ![u, b, c, e, g] - f u a e * A ![u, b, c, d, g] + f u a g * A ![u, b, c, d, e]
      + f u b c * A ![u, a, d, e, g] - f u b d * A ![u, a, c, e, g] + f u b e * A ![u, a, c, d, g]
      - f u b g * A ![u, a, c, d, e] + f u c d * A ![u, a, b, e, g] - f u c e * A ![u, a, b, d, g]
      + f u c g * A ![u, a, b, d, e] + f u d e * A ![u, a, b, c, g] - f u d g * A ![u, a, b, c, e]
      + f u e g * A ![u, a, b, c, d]) := by
  have h1 : asym (con (p := 2) (q := 4) (ften f) A) ![a, b, c, d, e, g]
      = ∑ u, asym (fun w : Fin 6 → Fin 6 => f u (w 0) (w 1) * A (Fin.cons u (fun i : Fin 4 => w i.succ.succ)))
        ![a, b, c, d, e, g] := by
    unfold asym; rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_sum]; congr 1
    refine sum_congr rfl fun u _ => ?_
    refine congrArg₂ (· * ·) rfl (congrArg A ?_)
    funext i; fin_cases i <;> rfl
  have h2 := fun u => asym_24 (X := f u) (hf u) (Y := fun x => A (Fin.cons u x)) (hA.contract u) a b c d e g
  rw [dext_eq, h1, sum_congr rfl fun u _ => h2 u, ← mul_sum]
  have k : -(1 / (2 * ((Nat.factorial 4 : ℕ) : ℝ))) * 48 = -1 := by norm_num [Nat.factorial]
  rw [← mul_assoc, k, neg_one_mul]; rfl

/-! ## Flux equations -/

theorem lin2 {q : ℕ} (C X Y : Ten 6 q) (a b : ℝ) : ∑ w, C w * (a * X w + b * Y w)
    = a * ∑ w, C w * X w + b * ∑ w, C w * Y w := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by ring

theorem fluxB_of (hH : Alt H) (h3 : Alt F3) (h5 : Alt F5)
    (h : ∀ i j, -(1 / 2) * (∑ a, ∑ b, f i a b * H ![a, b, j]) + 1 / 2 * (∑ b, F1 ![b] * F3 ![i, j, b])
      + 1 / 2 * ip F3 (i2 F5 i j)
    - (-(1 / 2) * (∑ a, ∑ b, f j a b * H ![a, b, i]) + 1 / 2 * (∑ b, F1 ![b] * F3 ![j, i, b])
      + 1 / 2 * ip F3 (i2 F5 j i)) = 0) {B : Ten 6 2} (hB : Alt B) :
    ip (dext f B) (H : Ten 6 (2 + 1)) + (ip (wedge B F1) (F3 : Ten 6 (2 + 1))
      + ip (wedge B F3) (F5 : Ten 6 (2 + 3))) = 0 := by
  have a1 : ip (dext f B) (H : Ten 6 (2 + 1)) = _ := adj1 B hH
  have a2 : ip (wedge B F1) (F3 : Ten 6 (2 + 1)) = _ := ip_wedge_l B F1 (G := F3) h3
  have a3 : ip (wedge B F3) (F5 : Ten 6 (2 + 3)) = _ := ip_wedge_l B F3 (G := F5) h5
  have b2 : ∀ u : Fin 2 → Fin 6, ip F1 (fun w => F3 (Fin.append u w : Fin (2 + 1) → Fin 6))
      = ∑ b, F1 ![b] * F3 ![u 0, u 1, b] := by
    intro u; rw [ip1]
    refine sum_congr rfl fun b _ => congrArg₂ (· * ·) rfl (congrArg F3 (funext fun k => ?_))
    fin_cases k <;> rfl
  have b3 : ∀ u : Fin 2 → Fin 6, ip F3 (fun w => F5 (Fin.append u w : Fin (2 + 3) → Fin 6))
      = ip F3 (i2 F5 (u 0) (u 1)) := by
    intro u; congr 1; funext w; refine congrArg F5 (funext fun k => ?_)
    fin_cases k <;> rfl
  simp only [b2] at a2; simp only [b3] at a3
  have z := sum_zero_of_asym (fun w : Fin 2 → Fin 6 => -(1 / 2) * (∑ a, ∑ b, f (w 0) a b * H ![a, b, w 1])
    + 1 / 2 * (∑ b, F1 ![b] * F3 ![w 0, w 1, b]) + 1 / 2 * ip F3 (i2 F5 (w 0) (w 1)))
    (fun v => by rw [asym_two]; exact h (v 0) (v 1)) hB
  rw [lin3] at z
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [a1, a2, a3, f2]; linarith

theorem fluxC1_of (h3 : Alt F3) (h5 : Alt F5)
    (h : ∀ i j, -(1 / 2) * (∑ a, ∑ b, f i a b * F3 ![a, b, j]) + -(1 / 2) * ip H (i2 F5 i j)
    - (-(1 / 2) * (∑ a, ∑ b, f j a b * F3 ![a, b, i]) + -(1 / 2) * ip H (i2 F5 j i)) = 0)
    {C : Ten 6 2} (hC : Alt C) :
    ip (dext f C) (F3 : Ten 6 (2 + 1)) - ip (wedge H C) (F5 : Ten 6 (3 + 2)) = 0 := by
  have a1 : ip (dext f C) (F3 : Ten 6 (2 + 1)) = _ := adj1 C h3
  have a2 : ip (wedge H C) (F5 : Ten 6 (3 + 2)) = _ := ip_wedge_r H C (G := F5) h5
  have b2 : ∀ w : Fin 2 → Fin 6, ip H (fun u => F5 (Fin.append u w : Fin (3 + 2) → Fin 6))
      = ip H (i2 F5 (w 0) (w 1)) := by
    intro w; congr 1; funext u
    have : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
    rw [this]; exact app32 h5 u _ _
  simp only [b2] at a2
  have z := sum_zero_of_asym (fun w : Fin 2 → Fin 6 => -(1 / 2) * (∑ a, ∑ b, f (w 0) a b * F3 ![a, b, w 1])
    + -(1 / 2) * ip H (i2 F5 (w 0) (w 1))) (fun v => by rw [asym_two]; exact h (v 0) (v 1)) hC
  rw [lin2] at z
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [a1, a2, f2]; linarith

theorem fluxC3_of (h5 : Alt F5)
    (h : ∀ n : Fin 15, (∑ a, ∑ b, f (W4 n 0) a b * F5 ![a, b, W4 n 1, W4 n 2, W4 n 3])
      - (∑ a, ∑ b, f (W4 n 1) a b * F5 ![a, b, W4 n 0, W4 n 2, W4 n 3])
      - (∑ a, ∑ b, f (W4 n 2) a b * F5 ![a, b, W4 n 1, W4 n 0, W4 n 3])
      - (∑ a, ∑ b, f (W4 n 3) a b * F5 ![a, b, W4 n 1, W4 n 2, W4 n 0]) = 0) {C : Ten 6 4} (hC : Alt C) :
    ip (dext f C) (F5 : Ten 6 (2 + 3)) = 0 := by
  have a1 : ip (dext f C) (F5 : Ten 6 (2 + 3)) = _ := adj3 C h5
  have hU : ∀ x : Fin 6, Alt (fun w : Fin 3 → Fin 6 =>
      (fun w : Fin 4 → Fin 6 => ∑ a, ∑ b, f (w 0) a b * F5 ![a, b, w 1, w 2, w 3]) (Fin.cons x w)) := by
    intro x v σ
    have k : ∀ (a b : Fin 6) (w : Fin 3 → Fin 6), F5 ![a, b, w 0, w 1, w 2] = i2 F5 a b w := by
      intro a b w; refine congrArg F5 (funext fun k => ?_); fin_cases k <;> rfl
    show ∑ a, ∑ b, f x a b * F5 ![a, b, (v ∘ σ) 0, (v ∘ σ) 1, (v ∘ σ) 2]
      = sg σ * ∑ a, ∑ b, f x a b * F5 ![a, b, v 0, v 1, v 2]
    simp only [k, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [alt_i2 h5 a b v σ]; ring
  have z := sum_zero_of_asym (fun w : Fin 4 → Fin 6 => ∑ a, ∑ b, f (w 0) a b * F5 ![a, b, w 1, w 2, w 3])
    (fun v => ext_list (B := (0 : Ten 6 4)) W4 al4 (alt_asym _) (fun _ _ => by simp) (fun n => by
      rw [asymA13 _ hU]; exact mul_eq_zero_of_right _ (h n)) v) hC
  rw [a1, z, mul_zero]

/-- The Jacobi identity needs to be checked for ordered indices only. -/
theorem jac_of (hf : ∀ a b c, f a b c = -f a c b)
    (h : ∀ e, ∀ n : Fin 20, ∑ u, (f u (W3 n 0) (W3 n 1) * f e u (W3 n 2) + f u (W3 n 1) (W3 n 2) * f e u (W3 n 0)
      + f u (W3 n 2) (W3 n 0) * f e u (W3 n 1)) = 0) (e a b c) :
    ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) = 0 := by
  have k : ∀ v : Fin 3 → Fin 6, asym (fun w : Fin 3 → Fin 6 => ∑ u, f u (w 0) (w 1) * f e u (w 2)) v
      = 2 * ∑ u, (f u (v 0) (v 1) * f e u (v 2) + f u (v 1) (v 2) * f e u (v 0) + f u (v 2) (v 0) * f e u (v 1)) := by
    intro v
    rw [asym_three]
    show (∑ u, f u (v 0) (v 1) * f e u (v 2)) - (∑ u, f u (v 0) (v 2) * f e u (v 1)) + _ + _ + _ + _ = _
    simp only [mul_sum, sum_add_distrib, mul_add]
    have s : ∀ a b c, ∑ u, f u a b * f e u c = -∑ u, f u b a * f e u c := fun a b c => by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [hf u a b]; ring
    simp only [← mul_sum]
    have s1 := s (v 0) (v 2) (v 1); have s2 := s (v 1) (v 0) (v 2); have s3 := s (v 2) (v 1) (v 0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have z := ext_list (A := asym (fun w : Fin 3 → Fin 6 => ∑ u, f u (w 0) (w 1) * f e u (w 2)))
    (B := (0 : Ten 6 3)) W3 al3 (alt_asym _) (fun _ _ => by simp)
    (fun n => by rw [k, h e n, mul_zero]; rfl) ![a, b, c]
  rw [k] at z
  have z' : 2 * ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) = 0 := z
  linarith

end QGdSTw
#print axioms QGdSTw.dext_five
#print axioms QGdSTw.fluxC3_of
#print axioms QGdSTw.jac_of
#print axioms QGdSTw.fluxB_of
#print axioms QGdSTw.frm5z
