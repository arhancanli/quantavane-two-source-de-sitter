import QGdSTwData

/-! # Type IIB: a table whose finite checks hold gives a solution at every zero of the polynomials in `E` -/

namespace QGdSTw
open Finset QGdS QGdSTo
set_option maxHeartbeats 1000000

namespace Data
variable (P : Data) (y : ℕ → ℝ)

/-! ## Values of the polynomials -/
theorem ev_big1 {n : ℕ} (s : ℤ) (A B : Fin n → Ent) :
    ev y (big n fun i => [pr s (A i) (B i)]) = (s : ℝ) * ∑ i, val y (A i) * val y (B i) := by
  rw [ev_big, mul_sum]; exact sum_congr rfl fun i _ => by rw [ev_pr, ev_nil, add_zero]
theorem ev_big2 (s : ℤ) (A B : Fin 6 → Fin 6 → Ent) :
    ev y (big2 s A B) = (s : ℝ) * ∑ a, ∑ b, val y (A a b) * val y (B a b) := by
  unfold big2; rw [ev_big, mul_sum]; exact sum_congr rfl fun a _ => ev_big1 y s _ _

theorem cfg_f (a b c) : (P.cfg y).f a b c = val y (P.f a b c) := rfl
theorem cfg_H : (P.cfg y).H = fr y P.cH 3 := rfl
theorem idx3 : ∀ i, W3 i = ![W3 i 0, W3 i 1, W3 i 2] := fun i => by funext k; fin_cases k <;> rfl
theorem idx4 : ∀ i, W4 i = ![W4 i 0, W4 i 1, W4 i 2, W4 i 3] := fun i => by funext k; fin_cases k <;> rfl
theorem idx5 : ∀ i, W5 i = ![W5 i 0, W5 i 1, W5 i 2, W5 i 3, W5 i 4] := fun i => by funext k; fin_cases k <;> rfl
theorem idx2 : ∀ i, W2 i = ![W2 i 0, W2 i 1] := fun i => by funext k; fin_cases k <;> rfl
theorem at3' (L) (i) : fr y L 3 (W3 i) = val y (E3 L (W3 i 0) (W3 i 1) (W3 i 2)) := by
  rw [← at3]; exact congrArg _ (idx3 i)
theorem at5' (L) (i) : fr y L 5 (W5 i) = val y (E5 L (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4)) := by
  rw [← at5]; exact congrArg _ (idx5 i)
theorem at5c (L) (x i) : fr y L 5 (Fin.cons x (W4 i)) = val y (E5 L x (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) := by
  rw [← at5]; refine congrArg _ (funext fun k => ?_); fin_cases k <;> rfl
theorem at5i (L) (a b i) : i2 (fr y L 5) a b (W3 i) = val y (E5 L a b (W3 i 0) (W3 i 1) (W3 i 2)) := by
  rw [← at5]; refine congrArg (fr y L 5) (funext fun k => ?_); fin_cases k <;> rfl

theorem ev_HH (s : ℤ) : ev y (P.rHH s) = (s : ℝ) * nsq (fr y P.cH 3) := by
  unfold rHH nsq; rw [ev_big1, ip3s (fr_alt _ _ _) (fr_alt _ _ _)]
  simp only [at3']; rfl
theorem ev_11 (s : ℤ) : ev y (P.r11 s) = (s : ℝ) * nsq (fr y P.c1 1) := by
  unfold r11; rw [ev_big1, nsq1]; simp only [at1, sq]; rfl
theorem ev_33 (s : ℤ) : ev y (P.r33 s) = (s : ℝ) * nsq (fr y P.c3 3) := by
  unfold r33 nsq; rw [ev_big1, ip3s (fr_alt _ _ _) (fr_alt _ _ _)]
  simp only [at3']; rfl
theorem ev_55 (s : ℤ) : ev y (P.r55 s) = (s : ℝ) * nsq (fr y P.c5 5) := by
  unfold r55 nsq; rw [ev_big1, ip5s (fr_alt _ _ _) (fr_alt _ _ _)]
  simp only [at5']; rfl

theorem ev_L1 (h0 : y 0 = 1) : ev y P.rL1
    = 4 - val y P.t1 - val y P.t2 + (nsq (fr y P.c1 1) + nsq (fr y P.c3 3) + nsq (fr y P.c5 5)) := by
  unfold rL1; rw [ev_app, ev_app, ev_app, ev_11, ev_33, ev_55, ev_cons, ev_pr, ev_pr, val_one y h0, ev_nil]
  simp only [h0]; push_cast; ring
theorem ev_L2 (h0 : y 0 = 1) : ev y P.rL2 = 2 * val y P.t1 + (P.w2 : ℝ) * val y P.t2 + 2 * nsq (fr y P.cH 3)
      - 4 * nsq (fr y P.c1 1) - 2 * nsq (fr y P.c3 3) := by
  unfold rL2; rw [ev_app, ev_app, ev_app, ev_HH, ev_11, ev_33, ev_pr, ev_pr, val_one y h0, ev_nil]
  push_cast; ring

theorem ev_Ein (h0 : y 0 = 1) (x z) : ev y (P.rEin x z) = 4 * ric (P.cfg y).f x z - 2 * cip (fr y P.cH 3) (fr y P.cH 3) x z
    - 2 * (cip (fr y P.c1 1) (fr y P.c1 1) x z + cip (fr y P.c3 3) (fr y P.c3 3) x z + cip (fr y P.c5 5) (fr y P.c5 5) x z)
    + if x = z then val y P.t1 * (if x ∈ P.I1 then -1 else 1) + val y P.t2 * (if x ∈ P.I2 then -1 else 1)
      + (nsq (fr y P.c1 1) + nsq (fr y P.c3 3) + nsq (fr y P.c5 5)) else 0 := by
  have a1 : cip (fr y P.c1 1) (fr y P.c1 1) x z = val y (P.F1 x) * val y (P.F1 z) := by
    rw [cip1, at1, at1]; rfl
  have a3 : ∀ L, cip (fr y L 3) (fr y L 3) x z = 1 / 2 * ∑ a, ∑ b, val y (E3 L x a b) * val y (E3 L z a b) := by
    intro L; rw [cip3']; simp only [at3]
  have a5 : cip (fr y P.c5 5) (fr y P.c5 5) x z = ∑ i, val y (P.F5 x (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3))
      * val y (P.F5 z (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) := by
    rw [cip5s (fr_alt _ _ _) (fr_alt _ _ _)]; simp only [at5c]; rfl
  unfold rEin
  rw [ev_app, ev_app, ev_app, ev_app, ev_app, ev_app, ev_app, ev_big2, ev_big2, ev_big2, ev_big2, ev_big2, ev_big1,
    ev_pr, ev_nil, a1, a3, a3, a5]
  unfold ric
  simp only [cfg_f]
  by_cases h : x = z
  · rw [if_pos h, if_pos h, ev_app, ev_app, ev_app, ev_11, ev_33, ev_55, ev_pr, ev_pr, val_one y h0, ev_nil]
    simp only [H, F3]; split_ifs <;> push_cast <;> ring
  · rw [if_neg h, if_neg h, ev_nil]; simp only [H, F3]; push_cast; ring

theorem ev_jac (e a b c) : ev y (P.rJac e a b c) = ∑ u, ((P.cfg y).f u a b * (P.cfg y).f e u c
    + (P.cfg y).f u b c * (P.cfg y).f e u a + (P.cfg y).f u c a * (P.cfg y).f e u b) := by
  unfold rJac; rw [ev_big]
  exact sum_congr rfl fun u _ => by rw [ev_pr, ev_pr, ev_pr, ev_nil]; simp only [cfg_f]; push_cast; ring
theorem ev_un (h0 : y 0 = 1) (b) : ev y (P.rUn b) = ∑ a, (P.cfg y).f a a b := by
  unfold rUn; rw [ev_big]
  exact sum_congr rfl fun a _ => by rw [ev_pr, ev_nil, val_one y h0, cfg_f]; push_cast; ring

theorem ev_rd (L) (a b c e) : ev y (P.rd (E3 L) a b c e) = dext (P.cfg y).f (fr y L 3) ![a, b, c, e] := by
  rw [dext_three (P.f_anti y) (fr_alt y L 3)]; unfold rd; rw [ev_big, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [ev_pr, ev_nil, at3, cfg_f]; push_cast; ring

theorem ev_B1 (h12 : P.I1 ≠ P.I2) (h0 : y 0 = 1) (i) :
    ev y (P.rB1 i) = dext (P.cfg y).f (fr y P.c1 1) (W2 i) - (P.cfg y).src 2 (W2 i) := by
  have k : dext (P.cfg y).f (fr y P.c1 1) (W2 i) = -∑ u, val y (P.f u (W2 i 0) (W2 i 1)) * val y (P.F1 u) := by
    refine (congrArg _ (idx2 i)).trans ?_
    rw [dext_one (P.f_anti y)]; simp only [at1, cfg_f]; rfl
  unfold rB1; rw [ev_app, ev_big1, k, P.src_at' y h12 h0 _ (mono2 i)]; push_cast; ring

theorem ev_w1 (a b c e) : ev y (P.rw1 a b c e) = -wedge (fr y P.cH 3) (fr y P.c1 1) ![a, b, c, e] := by
  rw [wedgeA31 (fr_alt _ _ _)]; unfold rw1
  simp only [ev_pr, ev_nil, at3, at1]
  show _ = -(val y (P.H a b c) * val y (P.F1 e) - val y (P.H a b e) * val y (P.F1 c) + val y (P.H a c e) * val y (P.F1 b)
    - val y (P.H b c e) * val y (P.F1 a))
  push_cast; ring

theorem ev_B3 (h12 : P.I1 ≠ P.I2) (h0 : y 0 = 1) (i) : ev y (P.rB3 i) = dext (P.cfg y).f (fr y P.c3 3) (W4 i)
    - wedge (fr y P.cH 3) (fr y P.c1 1) (W4 i) - (P.cfg y).src 4 (W4 i) := by
  have k1 : dext (P.cfg y).f (fr y P.c3 3) (W4 i) = _ := congrArg _ (idx4 i)
  have k2 : wedge (fr y P.cH 3) (fr y P.c1 1) (W4 i) = _ := congrArg _ (idx4 i)
  unfold rB3; rw [ev_app, ev_app, k1, k2, P.src_at' y h12 h0 _ (mono4 i), ev_w1]
  have := P.ev_rd y P.c3 (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)
  rw [show P.rd P.F3 = P.rd (E3 P.c3) from rfl, this]; ring

theorem ev_B5 : ev y P.rB5 = dext (P.cfg y).f (fr y P.c5 5) ![0, 1, 2, 3, 4, 5]
    - wedge (fr y P.cH 3) (fr y P.c3 3) ![0, 1, 2, 3, 4, 5] := by
  rw [dext_five (P.f_anti y) (fr_alt _ _ _), wedge_three_three (n := 6) (fr_alt _ _ _) (fr_alt _ _ _)]
  unfold rB5
  rw [ev_app, ev_big]
  simp only [ev_pr, ev_nil, at3, at5, cfg_f]
  rw [← sub_eq_zero]
  have k : ∀ u : Fin 6, (((-1 : ℤ) : ℝ) * (val y (P.f u 0 1) * val y (P.F5 u 2 3 4 5)) + (((1 : ℤ) : ℝ) * (val y (P.f u 0 2) * val y (P.F5 u 1 3 4 5))
      + (((-1 : ℤ) : ℝ) * (val y (P.f u 0 3) * val y (P.F5 u 1 2 4 5)) + (((1 : ℤ) : ℝ) * (val y (P.f u 0 4) * val y (P.F5 u 1 2 3 5))
      + (((-1 : ℤ) : ℝ) * (val y (P.f u 0 5) * val y (P.F5 u 1 2 3 4)) + (((-1 : ℤ) : ℝ) * (val y (P.f u 1 2) * val y (P.F5 u 0 3 4 5))
      + (((1 : ℤ) : ℝ) * (val y (P.f u 1 3) * val y (P.F5 u 0 2 4 5)) + (((-1 : ℤ) : ℝ) * (val y (P.f u 1 4) * val y (P.F5 u 0 2 3 5))
      + (((1 : ℤ) : ℝ) * (val y (P.f u 1 5) * val y (P.F5 u 0 2 3 4)) + (((-1 : ℤ) : ℝ) * (val y (P.f u 2 3) * val y (P.F5 u 0 1 4 5))
      + (((1 : ℤ) : ℝ) * (val y (P.f u 2 4) * val y (P.F5 u 0 1 3 5)) + (((-1 : ℤ) : ℝ) * (val y (P.f u 2 5) * val y (P.F5 u 0 1 3 4))
      + (((-1 : ℤ) : ℝ) * (val y (P.f u 3 4) * val y (P.F5 u 0 1 2 5)) + (((1 : ℤ) : ℝ) * (val y (P.f u 3 5) * val y (P.F5 u 0 1 2 4))
      + (((-1 : ℤ) : ℝ) * (val y (P.f u 4 5) * val y (P.F5 u 0 1 2 3)) + 0)))))))))))))))
      = -(val y (P.f u 0 1) * val y (E5 P.c5 u 2 3 4 5) - val y (P.f u 0 2) * val y (E5 P.c5 u 1 3 4 5)
      + val y (P.f u 0 3) * val y (E5 P.c5 u 1 2 4 5) - val y (P.f u 0 4) * val y (E5 P.c5 u 1 2 3 5)
      + val y (P.f u 0 5) * val y (E5 P.c5 u 1 2 3 4) + val y (P.f u 1 2) * val y (E5 P.c5 u 0 3 4 5)
      - val y (P.f u 1 3) * val y (E5 P.c5 u 0 2 4 5) + val y (P.f u 1 4) * val y (E5 P.c5 u 0 2 3 5)
      - val y (P.f u 1 5) * val y (E5 P.c5 u 0 2 3 4) + val y (P.f u 2 3) * val y (E5 P.c5 u 0 1 4 5)
      - val y (P.f u 2 4) * val y (E5 P.c5 u 0 1 3 5) + val y (P.f u 2 5) * val y (E5 P.c5 u 0 1 3 4)
      + val y (P.f u 3 4) * val y (E5 P.c5 u 0 1 2 5) - val y (P.f u 3 5) * val y (E5 P.c5 u 0 1 2 4)
      + val y (P.f u 4 5) * val y (E5 P.c5 u 0 1 2 3)) := by
    intro u; unfold F5; push_cast; ring
  rw [sum_congr rfl fun u _ => k u, sum_neg_distrib]
  unfold H F3; push_cast; ring

theorem ev_i2 (s : ℤ) (L) (i j) : ev y (P.ri2 s (E3 L) i j) = (s : ℝ) * ip (fr y L 3) (i2 (fr y P.c5 5) i j) := by
  unfold ri2; rw [ev_big1, ip3s (fr_alt _ _ _) (alt_i2 (m := 3) (fr_alt y P.c5 5) i j)]
  simp only [at3', at5i]; rfl

theorem ev_KB (i j) : ev y (P.rKB i j) = 2 * (-(1 / 2) * (∑ a, ∑ b, (P.cfg y).f i a b * fr y P.cH 3 ![a, b, j])
      + 1 / 2 * (∑ b, fr y P.c1 1 ![b] * fr y P.c3 3 ![i, j, b]) + 1 / 2 * ip (fr y P.c3 3) (i2 (fr y P.c5 5) i j)
    - (-(1 / 2) * (∑ a, ∑ b, (P.cfg y).f j a b * fr y P.cH 3 ![a, b, i])
      + 1 / 2 * (∑ b, fr y P.c1 1 ![b] * fr y P.c3 3 ![j, i, b]) + 1 / 2 * ip (fr y P.c3 3) (i2 (fr y P.c5 5) j i))) := by
  unfold rKB
  rw [show P.ri2 1 P.F3 = P.ri2 1 (E3 P.c3) from rfl, show P.ri2 (-1) P.F3 = P.ri2 (-1) (E3 P.c3) from rfl]
  rw [ev_app, ev_app, ev_app, ev_app, ev_app, ev_big2, ev_big2, ev_big1, ev_big1, ev_i2, ev_i2]
  simp only [at3, at1, cfg_f]
  unfold H F1 F3; push_cast; ring

theorem ev_K1 (i j) : ev y (P.rK1 i j) = 2 * (-(1 / 2) * (∑ a, ∑ b, (P.cfg y).f i a b * fr y P.c3 3 ![a, b, j])
      + -(1 / 2) * ip (fr y P.cH 3) (i2 (fr y P.c5 5) i j)
    - (-(1 / 2) * (∑ a, ∑ b, (P.cfg y).f j a b * fr y P.c3 3 ![a, b, i])
      + -(1 / 2) * ip (fr y P.cH 3) (i2 (fr y P.c5 5) j i))) := by
  unfold rK1
  rw [show P.ri2 1 P.H = P.ri2 1 (E3 P.cH) from rfl, show P.ri2 (-1) P.H = P.ri2 (-1) (E3 P.cH) from rfl]
  rw [ev_app, ev_app, ev_app, ev_big2, ev_big2, ev_i2, ev_i2]
  simp only [at3, cfg_f]
  unfold F3; push_cast; ring

theorem ev_K3 (i j k l) : ev y (P.rK3 i j k l) = (∑ a, ∑ b, (P.cfg y).f i a b * fr y P.c5 5 ![a, b, j, k, l])
      - (∑ a, ∑ b, (P.cfg y).f j a b * fr y P.c5 5 ![a, b, i, k, l])
      - (∑ a, ∑ b, (P.cfg y).f k a b * fr y P.c5 5 ![a, b, j, i, l])
      - (∑ a, ∑ b, (P.cfg y).f l a b * fr y P.c5 5 ![a, b, j, k, i]) := by
  unfold rK3
  rw [ev_app, ev_app, ev_app, ev_big2, ev_big2, ev_big2, ev_big2]
  simp only [at5, cfg_f]
  unfold F5; push_cast; ring

theorem ev_C0 : ev y P.rC0 = ip (fr y P.cH 3) (fr y P.c3 3) := by
  unfold rC0; rw [ev_big1, ip3s (fr_alt _ _ _) (fr_alt _ _ _)]
  simp only [at3']; unfold H F3; push_cast; ring

end Data
end QGdSTw
#print axioms QGdSTw.Data.ev_KB
#print axioms QGdSTw.Data.ev_B5
#print axioms QGdSTw.Data.ev_Ein
