import QGdSForm2

/-! # Products of forms of degree 2, 3, 4 in components

Component formulas written by a script, checked by Lean. -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {n q : ℕ}

theorem Alt.s3a {A : Ten n 3} (hA : Alt A) (a b c : Fin n) : A ![a, b, c] = -A ![b, a, c] := by
  rw [← hA.swap ![b, a, c] (i := 0) (j := 1) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl

theorem Alt.s3b {A : Ten n 3} (hA : Alt A) (a b c : Fin n) : A ![a, b, c] = -A ![a, c, b] := by
  rw [← hA.swap ![a, c, b] (i := 1) (j := 2) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl

theorem Alt.s4a {A : Ten n 4} (hA : Alt A) (a b c d : Fin n) : A ![a, b, c, d] = -A ![b, a, c, d] := by
  rw [← hA.swap ![b, a, c, d] (i := 0) (j := 1) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl

theorem Alt.s4b {A : Ten n 4} (hA : Alt A) (a b c d : Fin n) : A ![a, b, c, d] = -A ![a, c, b, d] := by
  rw [← hA.swap ![a, c, b, d] (i := 1) (j := 2) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl

theorem Alt.s4c {A : Ten n 4} (hA : Alt A) (a b c d : Fin n) : A ![a, b, c, d] = -A ![a, b, d, c] := by
  rw [← hA.swap ![a, b, d, c] (i := 2) (j := 3) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl

theorem asym_1 (g : Fin n → ℝ) {Y : Ten n q} (hY : Alt Y) (v : Fin (q + 1) → Fin n) :
    asym (fun w : Fin (q + 1) → Fin n => g (w 0) * Y (fun i => w i.succ)) v
      = q.factorial * ∑ p : Fin (q + 1), (if p = 0 then 1 else -1) *
        (g (v p) * Y (fun x => v (Equiv.swap 0 p x.succ))) := by
  rw [asym_succ, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have e : asym (fun w : Fin q → Fin n => g (v p) * Y w) (fun x => v (Equiv.swap 0 p x.succ))
      = g (v p) * asym Y (fun x => v (Equiv.swap 0 p x.succ)) := by
    unfold asym; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  change _ * asym (fun w : Fin q → Fin n => g (v p) * Y w) (fun x => v (Equiv.swap 0 p x.succ)) = _
  rw [e, asym_alt hY]; ring

theorem asym_13 (g : Fin n → ℝ) {Y : Ten n 3} (hY : Alt Y) (v : Fin 4 → Fin n) :
    asym (fun w : Fin 4 → Fin n => g (w 0) * Y (fun i => w i.succ)) v
      = 6 * (g (v 0) * Y ![v 1, v 2, v 3] - g (v 1) * Y ![v 0, v 2, v 3] - g (v 2) * Y ![v 1, v 0, v 3] - g (v 3) * Y ![v 1, v 2, v 0]) := by
  have e0 : (fun x : Fin 3 => v (Equiv.swap 0 0 x.succ)) = ![v 1, v 2, v 3] := by
    funext x; fin_cases x <;> rfl
  have e1 : (fun x : Fin 3 => v (Equiv.swap 0 1 x.succ)) = ![v 0, v 2, v 3] := by
    funext x; fin_cases x <;> rfl
  have e2 : (fun x : Fin 3 => v (Equiv.swap 0 2 x.succ)) = ![v 1, v 0, v 3] := by
    funext x; fin_cases x <;> rfl
  have e3 : (fun x : Fin 3 => v (Equiv.swap 0 3 x.succ)) = ![v 1, v 2, v 0] := by
    funext x; fin_cases x <;> rfl
  rw [asym_1 g hY, Fin.sum_univ_four, e0, e1, e2, e3, if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  norm_num [Nat.factorial]; ring

theorem asym_14 (g : Fin n → ℝ) {Y : Ten n 4} (hY : Alt Y) (v : Fin 5 → Fin n) :
    asym (fun w : Fin 5 → Fin n => g (w 0) * Y (fun i => w i.succ)) v
      = 24 * (g (v 0) * Y ![v 1, v 2, v 3, v 4] - g (v 1) * Y ![v 0, v 2, v 3, v 4] - g (v 2) * Y ![v 1, v 0, v 3, v 4] - g (v 3) * Y ![v 1, v 2, v 0, v 4] - g (v 4) * Y ![v 1, v 2, v 3, v 0]) := by
  have e0 : (fun x : Fin 4 => v (Equiv.swap 0 0 x.succ)) = ![v 1, v 2, v 3, v 4] := by
    funext x; fin_cases x <;> rfl
  have e1 : (fun x : Fin 4 => v (Equiv.swap 0 1 x.succ)) = ![v 0, v 2, v 3, v 4] := by
    funext x; fin_cases x <;> rfl
  have e2 : (fun x : Fin 4 => v (Equiv.swap 0 2 x.succ)) = ![v 1, v 0, v 3, v 4] := by
    funext x; fin_cases x <;> rfl
  have e3 : (fun x : Fin 4 => v (Equiv.swap 0 3 x.succ)) = ![v 1, v 2, v 0, v 4] := by
    funext x; fin_cases x <;> rfl
  have e4 : (fun x : Fin 4 => v (Equiv.swap 0 4 x.succ)) = ![v 1, v 2, v 3, v 0] := by
    funext x; fin_cases x <;> rfl
  rw [asym_1 g hY, Fin.sum_univ_five, e0, e1, e2, e3, e4, if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  norm_num [Nat.factorial]; ring

theorem asym_23 {X : Fin n → Fin n → ℝ} (hX : ∀ a b, X a b = -X b a) {Y : Ten n 3} (hY : Alt Y) (a b c d e : Fin n) :
    asym (fun w : Fin 5 → Fin n => X (w 0) (w 1) * Y (fun i => w i.succ.succ)) ![a, b, c, d, e]
      = 12 * (X a b * Y ![c, d, e] - X a c * Y ![b, d, e] + X a d * Y ![b, c, e] - X a e * Y ![b, c, d] + X b c * Y ![a, d, e] - X b d * Y
      ![a, c, e] + X b e * Y ![a, c, d] + X c d * Y ![a, b, e] - X c e * Y ![a, b, d] + X d e * Y ![a, b, c]) := by
  have k : ∀ (x : Fin n) (u : Fin 4 → Fin n), asym (fun w : Fin 4 → Fin n =>
      (fun w : Fin 5 → Fin n => X (w 0) (w 1) * Y (fun i => w i.succ.succ)) (Fin.cons x w)) u
      = 6 * (X x (u 0) * Y ![u 1, u 2, u 3] - X x (u 1) * Y ![u 0, u 2, u 3] - X x (u 2) * Y ![u 1, u 0, u 3] - X x (u 3) * Y ![u 1, u 2, u 0]) :=
    fun x u => asym_13 (X x) hY u
  rw [asym_succ, Fin.sum_univ_five]
  simp only [k]
  change (if (0 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (X a b * Y ![c, d, e] - X a c * Y ![b, d, e] - X a d * Y ![c, b, e] - X a e
      * Y ![c, d, b])) + (if (1 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (X b a * Y ![c, d, e] - X b c * Y ![a, d, e] - X b
      d * Y ![c, a, e] - X b e * Y ![c, d, a])) + (if (2 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (X c b * Y ![a, d, e] - X
      c a * Y ![b, d, e] - X c d * Y ![a, b, e] - X c e * Y ![a, d, b])) + (if (3 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 *
      (X d b * Y ![c, a, e] - X d c * Y ![b, a, e] - X d a * Y ![c, b, e] - X d e * Y ![c, a, b])) + (if (4 : Fin 5) = 0 then
      (1 : ℝ) else -1) * (6 * (X e b * Y ![c, d, a] - X e c * Y ![b, d, a] - X e d * Y ![c, b, a] - X e a * Y ![c, d, b])) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have f0 : Y ![c, b, e] = -Y ![b, c, e] := by linear_combination hY.s3a c b e
  have f1 : Y ![c, d, b] = Y ![b, c, d] := by linear_combination hY.s3b c d b - hY.s3a c b d
  have f2 : Y ![c, a, e] = -Y ![a, c, e] := by linear_combination hY.s3a c a e
  have f3 : Y ![c, d, a] = Y ![a, c, d] := by linear_combination hY.s3b c d a - hY.s3a c a d
  have f4 : Y ![a, d, b] = -Y ![a, b, d] := by linear_combination hY.s3b a d b
  have f5 : Y ![b, a, e] = -Y ![a, b, e] := by linear_combination hY.s3a b a e
  have f6 : Y ![c, a, b] = Y ![a, b, c] := by linear_combination hY.s3a c a b - hY.s3b a c b
  have f7 : Y ![b, d, a] = Y ![a, b, d] := by linear_combination hY.s3b b d a - hY.s3a b a d
  have f8 : Y ![c, b, a] = -Y ![a, b, c] := by linear_combination hY.s3a c b a - hY.s3b b c a + hY.s3a b a c
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, hX b a, hX c b, hX c a, hX d b, hX d c, hX d a, hX e b, hX e c, hX e d, hX e
    a]
  ring

theorem asym_24 {X : Fin n → Fin n → ℝ} (hX : ∀ a b, X a b = -X b a) {Y : Ten n 4} (hY : Alt Y) (a b c d e f : Fin n) :
    asym (fun w : Fin 6 → Fin n => X (w 0) (w 1) * Y (fun i => w i.succ.succ)) ![a, b, c, d, e, f]
      = 48 * (X a b * Y ![c, d, e, f] - X a c * Y ![b, d, e, f] + X a d * Y ![b, c, e, f] - X a e * Y ![b, c, d, f] + X a f * Y ![b, c, d,
      e] + X b c * Y ![a, d, e, f] - X b d * Y ![a, c, e, f] + X b e * Y ![a, c, d, f] - X b f * Y ![a, c, d, e] + X c d * Y
      ![a, b, e, f] - X c e * Y ![a, b, d, f] + X c f * Y ![a, b, d, e] + X d e * Y ![a, b, c, f] - X d f * Y ![a, b, c, e] +
      X e f * Y ![a, b, c, d]) := by
  have k : ∀ (x : Fin n) (u : Fin 5 → Fin n), asym (fun w : Fin 5 → Fin n =>
      (fun w : Fin 6 → Fin n => X (w 0) (w 1) * Y (fun i => w i.succ.succ)) (Fin.cons x w)) u
      = 24 * (X x (u 0) * Y ![u 1, u 2, u 3, u 4] - X x (u 1) * Y ![u 0, u 2, u 3, u 4] - X x (u 2) * Y ![u 1, u 0, u 3, u 4] - X x (u 3) * Y ![u 1, u 2, u 0, u 4] - X x (u 4) * Y ![u 1, u 2, u 3, u 0]) :=
    fun x u => asym_14 (X x) hY u
  rw [asym_succ, Fin.sum_univ_six]
  simp only [k]
  change (if (0 : Fin 6) = 0 then (1 : ℝ) else -1) * (24 * (X a b * Y ![c, d, e, f] - X a c * Y ![b, d, e, f] - X a d * Y ![c, b, e,
      f] - X a e * Y ![c, d, b, f] - X a f * Y ![c, d, e, b])) + (if (1 : Fin 6) = 0 then (1 : ℝ) else -1) * (24 * (X b a * Y
      ![c, d, e, f] - X b c * Y ![a, d, e, f] - X b d * Y ![c, a, e, f] - X b e * Y ![c, d, a, f] - X b f * Y ![c, d, e, a]))
      + (if (2 : Fin 6) = 0 then (1 : ℝ) else -1) * (24 * (X c b * Y ![a, d, e, f] - X c a * Y ![b, d, e, f] - X c d * Y ![a,
      b, e, f] - X c e * Y ![a, d, b, f] - X c f * Y ![a, d, e, b])) + (if (3 : Fin 6) = 0 then (1 : ℝ) else -1) * (24 * (X d
      b * Y ![c, a, e, f] - X d c * Y ![b, a, e, f] - X d a * Y ![c, b, e, f] - X d e * Y ![c, a, b, f] - X d f * Y ![c, a,
      e, b])) + (if (4 : Fin 6) = 0 then (1 : ℝ) else -1) * (24 * (X e b * Y ![c, d, a, f] - X e c * Y ![b, d, a, f] - X e d
      * Y ![c, b, a, f] - X e a * Y ![c, d, b, f] - X e f * Y ![c, d, a, b])) + (if (5 : Fin 6) = 0 then (1 : ℝ) else -1) *
      (24 * (X f b * Y ![c, d, e, a] - X f c * Y ![b, d, e, a] - X f d * Y ![c, b, e, a] - X f e * Y ![c, d, b, a] - X f a *
      Y ![c, d, e, b])) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have f0 : Y ![c, b, e, f] = -Y ![b, c, e, f] := by linear_combination hY.s4a c b e f
  have f1 : Y ![c, d, b, f] = Y ![b, c, d, f] := by linear_combination hY.s4b c d b f - hY.s4a c b d f
  have f2 : Y ![c, d, e, b] = -Y ![b, c, d, e] := by linear_combination hY.s4c c d e b - hY.s4b c d b e + hY.s4a c b d e
  have f3 : Y ![c, a, e, f] = -Y ![a, c, e, f] := by linear_combination hY.s4a c a e f
  have f4 : Y ![c, d, a, f] = Y ![a, c, d, f] := by linear_combination hY.s4b c d a f - hY.s4a c a d f
  have f5 : Y ![c, d, e, a] = -Y ![a, c, d, e] := by linear_combination hY.s4c c d e a - hY.s4b c d a e + hY.s4a c a d e
  have f6 : Y ![a, d, b, f] = -Y ![a, b, d, f] := by linear_combination hY.s4b a d b f
  have f7 : Y ![a, d, e, b] = Y ![a, b, d, e] := by linear_combination hY.s4c a d e b - hY.s4b a d b e
  have f8 : Y ![b, a, e, f] = -Y ![a, b, e, f] := by linear_combination hY.s4a b a e f
  have f9 : Y ![c, a, b, f] = Y ![a, b, c, f] := by linear_combination hY.s4a c a b f - hY.s4b a c b f
  have f10 : Y ![c, a, e, b] = -Y ![a, b, c, e] := by linear_combination hY.s4a c a e b - hY.s4c a c e b + hY.s4b a c b e
  have f11 : Y ![b, d, a, f] = Y ![a, b, d, f] := by linear_combination hY.s4b b d a f - hY.s4a b a d f
  have f12 : Y ![c, b, a, f] = -Y ![a, b, c, f] := by linear_combination hY.s4a c b a f - hY.s4b b c a f + hY.s4a b a c f
  have f13 : Y ![c, d, a, b] = Y ![a, b, c, d] := by linear_combination hY.s4b c d a b - hY.s4c c a d b + hY.s4a c a b d - hY.s4b a c b d
  have f14 : Y ![b, d, e, a] = -Y ![a, b, d, e] := by linear_combination hY.s4c b d e a - hY.s4b b d a e + hY.s4a b a d e
  have f15 : Y ![c, b, e, a] = Y ![a, b, c, e] := by linear_combination hY.s4a c b e a - hY.s4c b c e a + hY.s4b b c a e - hY.s4a b a c e
  have f16 : Y ![c, d, b, a] = -Y ![a, b, c, d] := by linear_combination hY.s4b c d b a - hY.s4c c b d a + hY.s4a c b a d - hY.s4b b c a d + hY.s4a b a c d
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, hX b a, hX c b, hX c a, hX d b, hX d c,
    hX d a, hX e b, hX e c, hX e d, hX e a, hX f b, hX f c, hX f d, hX f e, hX f a]
  ring

theorem Alt.wedge {p : ℕ} (A : Ten n p) (B : Ten n q) : Alt (wedge A B) := fun v σ => by
  unfold QGdS.wedge; rw [alt_asym]; ring

theorem Alt.dext {m : ℕ} (f : Fin n → Fin n → Fin n → ℝ) (A : Ten n (m + 1)) : Alt (dext f A) := fun v σ => by
  unfold QGdS.dext; rw [alt_asym]; ring

theorem dext_four {f : Fin n → Fin n → Fin n → ℝ} (hf : ∀ a b c, f a b c = -f a c b) {A : Ten n 4} (hA : Alt A) (a b c d e) :
    dext f A ![a, b, c, d, e] = -∑ u, (f u a b * A ![u, c, d, e] - f u a c * A ![u, b, d, e] + f u a d * A ![u, b, c, e] - f u a e * A ![u, b, c, d] + f u b c * A
      ![u, a, d, e] - f u b d * A ![u, a, c, e] + f u b e * A ![u, a, c, d] + f u c d * A ![u, a, b, e] - f u c e * A ![u, a,
      b, d] + f u d e * A ![u, a, b, c]) := by
  have h1 : asym (con (p := 2) (q := 3) (ften f) A) ![a, b, c, d, e]
      = ∑ u, asym (fun w : Fin 5 → Fin n => f u (w 0) (w 1) * A (Fin.cons u (fun i : Fin 3 => w i.succ.succ))) ![a, b, c, d, e] := by
    unfold asym; rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_sum]; congr 1
    refine sum_congr rfl fun u _ => ?_
    refine congrArg₂ (· * ·) rfl (congrArg A ?_)
    funext i; fin_cases i <;> rfl
  have h2 : ∀ u, asym (fun w : Fin 5 → Fin n => f u (w 0) (w 1) * A (Fin.cons u (fun i : Fin 3 => w i.succ.succ))) ![a, b, c, d, e]
      = 12 * (f u a b * A ![u, c, d, e] - f u a c * A ![u, b, d, e] + f u a d * A ![u, b, c, e] - f u a e * A ![u, b, c, d] + f u b c * A
      ![u, a, d, e] - f u b d * A ![u, a, c, e] + f u b e * A ![u, a, c, d] + f u c d * A ![u, a, b, e] - f u c e * A ![u, a,
      b, d] + f u d e * A ![u, a, b, c]) :=
    fun u => asym_23 (X := f u) (hf u) (Y := fun x => A (Fin.cons u x)) (hA.contract u) a b c d e
  rw [dext_eq, h1, sum_congr rfl fun u _ => h2 u, ← mul_sum]
  norm_num [Nat.factorial]; ring

theorem wedge_three_two {A : Ten n 3} {B : Ten n 2} (hA : Alt A) (hB : Alt B) (a b c d e : Fin n) :
    wedge A B ![a, b, c, d, e] = A ![a, b, c] * B ![d, e] - A ![a, b, d] * B ![c, e] + A ![a, b, e] * B ![c, d] + A ![a, c, d] * B ![b, e] - A ![a, c, e] * B
      ![b, d] + A ![a, d, e] * B ![b, c] - A ![b, c, d] * B ![a, e] + A ![b, c, e] * B ![a, d] - A ![b, d, e] * B ![a, c] + A
      ![c, d, e] * B ![a, b] := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 5, T = fun w => A (w ∘ Fin.castAdd 2) * B (w ∘ Fin.natAdd 3) := ⟨_, rfl⟩
  have k : ∀ x a b c d, asym (fun w : Fin 4 → Fin n => T (Fin.cons x w)) ![a, b, c, d]
      = 4 * (A ![x, a, b] * B ![c, d] - A ![x, a, c] * B ![b, d] + A ![x, a, d] * B ![b, c]
        + A ![x, b, c] * B ![a, d] - A ![x, b, d] * B ![a, c] + A ![x, c, d] * B ![a, b]) := by
    intro x a b c d
    have s : ∀ a b c d, T (Fin.cons x ![a, b, c, d]) = A ![x, a, b] * B ![c, d] := by
      intro a b c d; rw [hT]
      exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
        (congrArg B (funext fun i => by fin_cases i <;> rfl))
    rw [asym_four]
    · simp only [s]
    · intro a b c d; rw [s, s, hA.s3b x a b]; ring
    · intro a b c d; rw [s, s, hB.two c d]; ring
  have h : wedge A B ![a, b, c, d, e] = 1 / (((Nat.factorial 3 : ℕ) : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ)) * asym T ![a, b, c, d, e] := by
    rw [hT]; rfl
  have e0 : (fun x : Fin 4 => ![a, b, c, d, e] (Equiv.swap 0 0 x.succ)) = ![b, c, d, e] := by
    funext x; fin_cases x <;> rfl
  have e1 : (fun x : Fin 4 => ![a, b, c, d, e] (Equiv.swap 0 1 x.succ)) = ![a, c, d, e] := by
    funext x; fin_cases x <;> rfl
  have e2 : (fun x : Fin 4 => ![a, b, c, d, e] (Equiv.swap 0 2 x.succ)) = ![b, a, d, e] := by
    funext x; fin_cases x <;> rfl
  have e3 : (fun x : Fin 4 => ![a, b, c, d, e] (Equiv.swap 0 3 x.succ)) = ![b, c, a, e] := by
    funext x; fin_cases x <;> rfl
  have e4 : (fun x : Fin 4 => ![a, b, c, d, e] (Equiv.swap 0 4 x.succ)) = ![b, c, d, a] := by
    funext x; fin_cases x <;> rfl
  rw [h, asym_succ, Fin.sum_univ_five, e0, e1, e2, e3, e4]
  change _ * ((if (0 : Fin 5) = 0 then (1 : ℝ) else -1) * asym (fun w : Fin 4 → Fin n => T (Fin.cons a w)) ![b, c, d, e] + (if (1 : Fin 5)
      = 0 then (1 : ℝ) else -1) * asym (fun w : Fin 4 → Fin n => T (Fin.cons b w)) ![a, c, d, e] + (if (2 : Fin 5) = 0 then
      (1 : ℝ) else -1) * asym (fun w : Fin 4 → Fin n => T (Fin.cons c w)) ![b, a, d, e] + (if (3 : Fin 5) = 0 then (1 : ℝ)
      else -1) * asym (fun w : Fin 4 → Fin n => T (Fin.cons d w)) ![b, c, a, e] + (if (4 : Fin 5) = 0 then (1 : ℝ) else -1) *
      asym (fun w : Fin 4 → Fin n => T (Fin.cons e w)) ![b, c, d, a]) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), k, k, k, k, k]
  have f0 : A ![b, a, c] = -A ![a, b, c] := by linear_combination hA.s3a b a c
  have f1 : A ![b, a, d] = -A ![a, b, d] := by linear_combination hA.s3a b a d
  have f2 : A ![b, a, e] = -A ![a, b, e] := by linear_combination hA.s3a b a e
  have f3 : A ![c, b, a] = -A ![a, b, c] := by linear_combination hA.s3a c b a - hA.s3b b c a + hA.s3a b a c
  have f4 : A ![c, b, d] = -A ![b, c, d] := by linear_combination hA.s3a c b d
  have f5 : A ![c, b, e] = -A ![b, c, e] := by linear_combination hA.s3a c b e
  have f6 : A ![c, a, d] = -A ![a, c, d] := by linear_combination hA.s3a c a d
  have f7 : A ![c, a, e] = -A ![a, c, e] := by linear_combination hA.s3a c a e
  have f8 : A ![d, b, c] = A ![b, c, d] := by linear_combination hA.s3a d b c - hA.s3b b d c
  have f9 : A ![d, b, a] = -A ![a, b, d] := by linear_combination hA.s3a d b a - hA.s3b b d a + hA.s3a b a d
  have f10 : A ![d, b, e] = -A ![b, d, e] := by linear_combination hA.s3a d b e
  have f11 : A ![d, c, a] = -A ![a, c, d] := by linear_combination hA.s3a d c a - hA.s3b c d a + hA.s3a c a d
  have f12 : A ![d, c, e] = -A ![c, d, e] := by linear_combination hA.s3a d c e
  have f13 : A ![d, a, e] = -A ![a, d, e] := by linear_combination hA.s3a d a e
  have f14 : A ![e, b, c] = A ![b, c, e] := by linear_combination hA.s3a e b c - hA.s3b b e c
  have f15 : A ![e, b, d] = A ![b, d, e] := by linear_combination hA.s3a e b d - hA.s3b b e d
  have f16 : A ![e, b, a] = -A ![a, b, e] := by linear_combination hA.s3a e b a - hA.s3b b e a + hA.s3a b a e
  have f17 : A ![e, c, d] = A ![c, d, e] := by linear_combination hA.s3a e c d - hA.s3b c e d
  have f18 : A ![e, c, a] = -A ![a, c, e] := by linear_combination hA.s3a e c a - hA.s3b c e a + hA.s3a c a e
  have f19 : A ![e, d, a] = -A ![a, d, e] := by linear_combination hA.s3a e d a - hA.s3b d e a + hA.s3a d a e
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, hB.two b a, hB.two c a,
    hB.two d a]
  norm_num [Nat.factorial]; ring

theorem wedge_two_four {A : Ten n 2} {B : Ten n 4} (hA : Alt A) (hB : Alt B) (a b c d e f : Fin n) :
    wedge A B ![a, b, c, d, e, f] = A ![a, b] * B ![c, d, e, f] - A ![a, c] * B ![b, d, e, f] + A ![a, d] * B ![b, c, e, f] - A ![a, e] * B ![b, c, d, f] + A
      ![a, f] * B ![b, c, d, e] + A ![b, c] * B ![a, d, e, f] - A ![b, d] * B ![a, c, e, f] + A ![b, e] * B ![a, c, d, f] - A
      ![b, f] * B ![a, c, d, e] + A ![c, d] * B ![a, b, e, f] - A ![c, e] * B ![a, b, d, f] + A ![c, f] * B ![a, b, d, e] + A
      ![d, e] * B ![a, b, c, f] - A ![d, f] * B ![a, b, c, e] + A ![e, f] * B ![a, b, c, d] := by
  have h : wedge A B ![a, b, c, d, e, f] = 1 / (((Nat.factorial 2 : ℕ) : ℝ) * ((Nat.factorial 4 : ℕ) : ℝ)) *
      asym (fun w : Fin 6 → Fin n => A ![w 0, w 1] * B (fun i => w i.succ.succ)) ![a, b, c, d, e, f] := by
    unfold wedge; congr 2
    funext w
    exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
      (congrArg B (funext fun i => by fin_cases i <;> rfl))
  rw [h, asym_24 (X := fun a b => A ![a, b]) (fun a b => hA.two a b) hB]
  norm_num [Nat.factorial]; ring

theorem wedge_three_three {A B : Ten n 3} (hA : Alt A) (hB : Alt B) (a b c d e f : Fin n) :
    wedge A B ![a, b, c, d, e, f] = A ![a, b, c] * B ![d, e, f] - A ![a, b, d] * B ![c, e, f] + A ![a, b, e] * B ![c, d, f] - A ![a, b, f] * B ![c, d, e] + A
      ![a, c, d] * B ![b, e, f] - A ![a, c, e] * B ![b, d, f] + A ![a, c, f] * B ![b, d, e] + A ![a, d, e] * B ![b, c, f] - A
      ![a, d, f] * B ![b, c, e] + A ![a, e, f] * B ![b, c, d] - A ![b, c, d] * B ![a, e, f] + A ![b, c, e] * B ![a, d, f] - A
      ![b, c, f] * B ![a, d, e] - A ![b, d, e] * B ![a, c, f] + A ![b, d, f] * B ![a, c, e] - A ![b, e, f] * B ![a, c, d] + A
      ![c, d, e] * B ![a, b, f] - A ![c, d, f] * B ![a, b, e] + A ![c, e, f] * B ![a, b, d] - A ![d, e, f] * B ![a, b, c] := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 6, T = fun w => A ![w 0, w 1, w 2] * B (fun i => w i.succ.succ.succ) := ⟨_, rfl⟩
  have h : wedge A B ![a, b, c, d, e, f] = 1 / (((Nat.factorial 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ)) * asym T ![a, b, c, d, e, f] := by
    rw [hT]; unfold wedge; congr 2
    funext w
    exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
      (congrArg B (funext fun i => by fin_cases i <;> rfl))
  have k : ∀ x a b c d e, asym (fun w : Fin 5 → Fin n => T (Fin.cons x w)) ![a, b, c, d, e]
      = 12 * (A ![x, a, b] * B ![c, d, e] - A ![x, a, c] * B ![b, d, e] + A ![x, a, d] * B ![b, c, e] - A ![x, a, e] * B ![b, c, d] + A
      ![x, b, c] * B ![a, d, e] - A ![x, b, d] * B ![a, c, e] + A ![x, b, e] * B ![a, c, d] + A ![x, c, d] * B ![a, b, e] - A
      ![x, c, e] * B ![a, b, d] + A ![x, d, e] * B ![a, b, c]) := by
    intro x a b c d e; rw [hT]
    exact asym_23 (X := fun a b => A ![x, a, b]) (fun a b => hA.s3b x a b) hB a b c d e
  have e0 : (fun x : Fin 5 => ![a, b, c, d, e, f] (Equiv.swap 0 0 x.succ)) = ![b, c, d, e, f] := by
    funext x; fin_cases x <;> rfl
  have e1 : (fun x : Fin 5 => ![a, b, c, d, e, f] (Equiv.swap 0 1 x.succ)) = ![a, c, d, e, f] := by
    funext x; fin_cases x <;> rfl
  have e2 : (fun x : Fin 5 => ![a, b, c, d, e, f] (Equiv.swap 0 2 x.succ)) = ![b, a, d, e, f] := by
    funext x; fin_cases x <;> rfl
  have e3 : (fun x : Fin 5 => ![a, b, c, d, e, f] (Equiv.swap 0 3 x.succ)) = ![b, c, a, e, f] := by
    funext x; fin_cases x <;> rfl
  have e4 : (fun x : Fin 5 => ![a, b, c, d, e, f] (Equiv.swap 0 4 x.succ)) = ![b, c, d, a, f] := by
    funext x; fin_cases x <;> rfl
  have e5 : (fun x : Fin 5 => ![a, b, c, d, e, f] (Equiv.swap 0 5 x.succ)) = ![b, c, d, e, a] := by
    funext x; fin_cases x <;> rfl
  rw [h, asym_succ, Fin.sum_univ_six, e0, e1, e2, e3, e4, e5]
  change _ * ((if (0 : Fin 6) = 0 then (1 : ℝ) else -1) * asym (fun w : Fin 5 → Fin n => T (Fin.cons a w)) ![b, c, d, e, f] + (if (1 : Fin
      6) = 0 then (1 : ℝ) else -1) * asym (fun w : Fin 5 → Fin n => T (Fin.cons b w)) ![a, c, d, e, f] + (if (2 : Fin 6) = 0
      then (1 : ℝ) else -1) * asym (fun w : Fin 5 → Fin n => T (Fin.cons c w)) ![b, a, d, e, f] + (if (3 : Fin 6) = 0 then (1
      : ℝ) else -1) * asym (fun w : Fin 5 → Fin n => T (Fin.cons d w)) ![b, c, a, e, f] + (if (4 : Fin 6) = 0 then (1 : ℝ)
      else -1) * asym (fun w : Fin 5 → Fin n => T (Fin.cons e w)) ![b, c, d, a, f] + (if (5 : Fin 6) = 0 then (1 : ℝ) else
      -1) * asym (fun w : Fin 5 → Fin n => T (Fin.cons f w)) ![b, c, d, e, a]) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), k, k, k, k, k, k]
  have f0 : A ![b, a, c] = -A ![a, b, c] := by linear_combination hA.s3a b a c
  have f1 : A ![b, a, d] = -A ![a, b, d] := by linear_combination hA.s3a b a d
  have f2 : A ![b, a, e] = -A ![a, b, e] := by linear_combination hA.s3a b a e
  have f3 : A ![b, a, f] = -A ![a, b, f] := by linear_combination hA.s3a b a f
  have f4 : A ![c, b, a] = -A ![a, b, c] := by linear_combination hA.s3a c b a - hA.s3b b c a + hA.s3a b a c
  have f5 : A ![c, b, d] = -A ![b, c, d] := by linear_combination hA.s3a c b d
  have f6 : A ![c, b, e] = -A ![b, c, e] := by linear_combination hA.s3a c b e
  have f7 : A ![c, b, f] = -A ![b, c, f] := by linear_combination hA.s3a c b f
  have f8 : A ![c, a, d] = -A ![a, c, d] := by linear_combination hA.s3a c a d
  have f9 : A ![c, a, e] = -A ![a, c, e] := by linear_combination hA.s3a c a e
  have f10 : A ![c, a, f] = -A ![a, c, f] := by linear_combination hA.s3a c a f
  have f11 : A ![d, b, c] = A ![b, c, d] := by linear_combination hA.s3a d b c - hA.s3b b d c
  have f12 : A ![d, b, a] = -A ![a, b, d] := by linear_combination hA.s3a d b a - hA.s3b b d a + hA.s3a b a d
  have f13 : A ![d, b, e] = -A ![b, d, e] := by linear_combination hA.s3a d b e
  have f14 : A ![d, b, f] = -A ![b, d, f] := by linear_combination hA.s3a d b f
  have f15 : A ![d, c, a] = -A ![a, c, d] := by linear_combination hA.s3a d c a - hA.s3b c d a + hA.s3a c a d
  have f16 : A ![d, c, e] = -A ![c, d, e] := by linear_combination hA.s3a d c e
  have f17 : A ![d, c, f] = -A ![c, d, f] := by linear_combination hA.s3a d c f
  have f18 : A ![d, a, e] = -A ![a, d, e] := by linear_combination hA.s3a d a e
  have f19 : A ![d, a, f] = -A ![a, d, f] := by linear_combination hA.s3a d a f
  have f20 : A ![e, b, c] = A ![b, c, e] := by linear_combination hA.s3a e b c - hA.s3b b e c
  have f21 : A ![e, b, d] = A ![b, d, e] := by linear_combination hA.s3a e b d - hA.s3b b e d
  have f22 : A ![e, b, a] = -A ![a, b, e] := by linear_combination hA.s3a e b a - hA.s3b b e a + hA.s3a b a e
  have f23 : A ![e, b, f] = -A ![b, e, f] := by linear_combination hA.s3a e b f
  have f24 : A ![e, c, d] = A ![c, d, e] := by linear_combination hA.s3a e c d - hA.s3b c e d
  have f25 : A ![e, c, a] = -A ![a, c, e] := by linear_combination hA.s3a e c a - hA.s3b c e a + hA.s3a c a e
  have f26 : A ![e, c, f] = -A ![c, e, f] := by linear_combination hA.s3a e c f
  have f27 : A ![e, d, a] = -A ![a, d, e] := by linear_combination hA.s3a e d a - hA.s3b d e a + hA.s3a d a e
  have f28 : A ![e, d, f] = -A ![d, e, f] := by linear_combination hA.s3a e d f
  have f29 : A ![e, a, f] = -A ![a, e, f] := by linear_combination hA.s3a e a f
  have f30 : A ![f, b, c] = A ![b, c, f] := by linear_combination hA.s3a f b c - hA.s3b b f c
  have f31 : A ![f, b, d] = A ![b, d, f] := by linear_combination hA.s3a f b d - hA.s3b b f d
  have f32 : A ![f, b, e] = A ![b, e, f] := by linear_combination hA.s3a f b e - hA.s3b b f e
  have f33 : A ![f, b, a] = -A ![a, b, f] := by linear_combination hA.s3a f b a - hA.s3b b f a + hA.s3a b a f
  have f34 : A ![f, c, d] = A ![c, d, f] := by linear_combination hA.s3a f c d - hA.s3b c f d
  have f35 : A ![f, c, e] = A ![c, e, f] := by linear_combination hA.s3a f c e - hA.s3b c f e
  have f36 : A ![f, c, a] = -A ![a, c, f] := by linear_combination hA.s3a f c a - hA.s3b c f a + hA.s3a c a f
  have f37 : A ![f, d, e] = A ![d, e, f] := by linear_combination hA.s3a f d e - hA.s3b d f e
  have f38 : A ![f, d, a] = -A ![a, d, f] := by linear_combination hA.s3a f d a - hA.s3b d f a + hA.s3a d a f
  have f39 : A ![f, e, a] = -A ![a, e, f] := by linear_combination hA.s3a f e a - hA.s3b e f a + hA.s3a e a f
  have g0 : B ![b, a, f] = -B ![a, b, f] := by linear_combination hB.s3a b a f
  have g1 : B ![b, a, e] = -B ![a, b, e] := by linear_combination hB.s3a b a e
  have g2 : B ![b, a, d] = -B ![a, b, d] := by linear_combination hB.s3a b a d
  have g3 : B ![c, a, f] = -B ![a, c, f] := by linear_combination hB.s3a c a f
  have g4 : B ![c, a, e] = -B ![a, c, e] := by linear_combination hB.s3a c a e
  have g5 : B ![b, c, a] = B ![a, b, c] := by linear_combination hB.s3b b c a - hB.s3a b a c
  have g6 : B ![d, a, f] = -B ![a, d, f] := by linear_combination hB.s3a d a f
  have g7 : B ![c, d, a] = B ![a, c, d] := by linear_combination hB.s3b c d a - hB.s3a c a d
  have g8 : B ![b, d, a] = B ![a, b, d] := by linear_combination hB.s3b b d a - hB.s3a b a d
  have g9 : B ![d, e, a] = B ![a, d, e] := by linear_combination hB.s3b d e a - hB.s3a d a e
  have g10 : B ![c, e, a] = B ![a, c, e] := by linear_combination hB.s3b c e a - hB.s3a c a e
  have g11 : B ![b, e, a] = B ![a, b, e] := by linear_combination hB.s3b b e a - hB.s3a b a e
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24,
    f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10,
    g11]
  norm_num [Nat.factorial]; ring

end QGdS
#print axioms QGdS.dext_four
#print axioms QGdS.wedge_three_two
#print axioms QGdS.wedge_two_four
#print axioms QGdS.wedge_three_three