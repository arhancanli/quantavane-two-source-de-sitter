import QGdSTwLift

/-! # Type IIA configurations given by tables, with `F₀`, `F₂`, `H` and two sets of six-branes; every equation as a polynomial

The checker of `QGdSTwPoly` is used unchanged; `QGdSTwData` treats type IIB, this file treats type IIA with `F₄ = F₆ = 0`. -/

namespace QGdSs6
open Finset QGdS QGdSTo QGdSTw QGdSEx
open QGdSTw.Data (fr fr_alt at2 at3 at3' big2 ev_big1 ev_big2)
set_option maxHeartbeats 1000000

/-! ## Forms of degree zero -/

/-- A product with a zero-form. -/
theorem wedge0 {n : ℕ} {A : Ten n 3} (hA : Alt A) (B : Ten n 0) (v : Fin 3 → Fin n) :
    (wedge A B : Ten n (3 + 0)) v = A v * B ![] := by
  have hT : Alt (fun w : Fin 3 → Fin n => A w * B ![]) := fun v σ => by
    show A (v ∘ σ) * B ![] = sg σ * (A v * B ![]); rw [hA v σ]; ring
  have e : (fun w : Fin (3 + 0) → Fin n => A (w ∘ Fin.castAdd 0) * B (w ∘ Fin.natAdd 3))
      = fun w : Fin 3 → Fin n => A w * B ![] := by
    funext w; exact congrArg₂ (· * ·) rfl (congrArg B (Subsingleton.elim _ _))
  unfold wedge
  rw [e, show asym (fun w : Fin 3 → Fin n => A w * B ![]) v = _ from asym_alt hT v]
  norm_num [Nat.factorial]
  ring

section
variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F0 : Ten 6 0} {F2 : Ten 6 2}

/-- The `H` equation for `F₄ = F₆ = 0` from its components. -/
theorem fluxB_A (hH : Alt H) (h2 : Alt F2)
    (h : ∀ i j, -(1 / 2) * (∑ a, ∑ b, f i a b * H ![a, b, j]) + 1 / 2 * (F0 ![] * F2 ![i, j])
      - (-(1 / 2) * (∑ a, ∑ b, f j a b * H ![a, b, i]) + 1 / 2 * (F0 ![] * F2 ![j, i])) = 0) {B : Ten 6 2} (hB : Alt B) :
    ip (dext f B) (H : Ten 6 (2 + 1)) + ip (wedge B F0) (F2 : Ten 6 (2 + 0)) = 0 := by
  have a1 : ip (dext f B) (H : Ten 6 (2 + 1)) = _ := adj1 B hH
  have a2 : ip (wedge B F0) (F2 : Ten 6 (2 + 0)) = _ := ip_wedge_l B F0 (G := F2) h2
  have b2 : ∀ u : Fin 2 → Fin 6, ip F0 (fun w => F2 (Fin.append u w : Fin (2 + 0) → Fin 6)) = F0 ![] * F2 ![u 0, u 1] := by
    intro u
    have z : ∀ g : (Fin 0 → Fin 6) → ℝ, ∑ w, g w = g ![] := fun g =>
      Fintype.sum_eq_single ![] (fun w hw => absurd (Subsingleton.elim _ _) hw)
    unfold ip
    rw [z, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    refine congrArg₂ (· * ·) rfl (congrArg F2 (funext fun k => ?_))
    fin_cases k <;> rfl
  simp only [b2] at a2
  have z := sum_zero_of_asym (fun w : Fin 2 → Fin 6 => -(1 / 2) * (∑ a, ∑ b, f (w 0) a b * H ![a, b, w 1])
    + 1 / 2 * (F0 ![] * F2 ![w 0, w 1])) (fun v => by rw [asym_two]; exact h (v 0) (v 1)) hB
  rw [lin2] at z
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [a1, a2, f2]; linarith

/-- `d ⋆ F₂ = 0` from its components. -/
theorem fluxC0_A (h2 : Alt F2) (h : ∀ i, ∑ a, ∑ b, f i a b * F2 ![a, b] = 0) (C : Ten 6 1) :
    ip (dext f C) (F2 : Ten 6 (2 + 0)) = 0 := by
  rw [adj0 C h2]; simp only [h, mul_zero, sum_const_zero]
end

/-! ## Tables and polynomials -/

/-- A type IIA configuration: `f`, `H`, the two source sets of `Data` (its `c1`, `c3`, `c5` are not used), `F₀` and `F₂`. -/
structure DatA extends Data where
  c0 : Ent
  c2 : List (ℕ × Ent)

namespace DatA
variable (P : DatA)

def F2 (a b : Fin 6) : Ent := E2 P.c2 a b
def f0 : List (ℕ × Ent) := [(0, P.c0)]
def a00 (s : ℤ) : Mon := [pr s P.c0 P.c0]
def a22 (s : ℤ) : Mon := big 15 fun i => [pr s (P.F2 (W2 i 0) (W2 i 1)) (P.F2 (W2 i 0) (W2 i 1))]
def aL1 : Mon := [(4, 0, 0), pr (-1) P.t1 one, pr (-1) P.t2 one] ++ (P.a00 1 ++ P.a22 1)
def aL2 : Mon := [pr 3 P.t1 one, pr 3 P.t2 one] ++ (P.rHH 2 ++ (P.a00 (-5) ++ P.a22 (-3)))
def aE (x z : Fin 6) : Mon := big2 (-2) (fun a c => P.f a x c) (fun a c => P.f c z a) ++
  (big2 (-2) (fun a c => P.f a x c) (fun a c => P.f a z c) ++ (big2 1 (P.f x) (P.f z) ++
  (big2 (-1) (P.H x) (P.H z) ++ ((big 6 fun a => [pr (-2) (P.F2 x a) (P.F2 z a)]) ++
    if x = z then [pr (if x ∈ P.I1 then -1 else 1) P.t1 one, pr (if x ∈ P.I2 then -1 else 1) P.t2 one] ++
      (P.a00 1 ++ P.a22 1) else []))))
/-- `dF₂` -/
def aD (a b c : Fin 6) : Mon := big 6 fun u =>
  [pr (-1) (P.f u a b) (P.F2 u c), pr (-1) (P.f u b c) (P.F2 u a), pr (-1) (P.f u c a) (P.F2 u b)]
/-- `dF₂ - F₀ H - sources` -/
def aB2 (i : Fin 20) : Mon := P.aD (W3 i 0) (W3 i 1) (W3 i 2) ++
  ([pr (-1) (P.H (W3 i 0) (W3 i 1) (W3 i 2)) P.c0] ++ P.rS (W3 i))
/-- `H ∧ F₂` -/
def aW (a b c d e : Fin 6) : Mon := [pr 1 (P.H a b c) (P.F2 d e), pr (-1) (P.H a b d) (P.F2 c e), pr 1 (P.H a b e) (P.F2 c d),
  pr 1 (P.H a c d) (P.F2 b e), pr (-1) (P.H a c e) (P.F2 b d), pr 1 (P.H a d e) (P.F2 b c), pr (-1) (P.H b c d) (P.F2 a e),
  pr 1 (P.H b c e) (P.F2 a d), pr (-1) (P.H b d e) (P.F2 a c), pr 1 (P.H c d e) (P.F2 a b)]
def aKB (i j : Fin 6) : Mon := big2 (-1) (P.f i) (fun a b => P.H a b j) ++
  (big2 1 (P.f j) (fun a b => P.H a b i) ++ [pr 1 P.c0 (P.F2 i j), pr (-1) P.c0 (P.F2 j i)])
def aKC (i : Fin 6) : Mon := big2 1 (P.f i) P.F2

variable (y : ℕ → ℝ)

/-- The configuration, `Λ = 1`. -/
noncomputable def cfgA : Config 6 where
  f := (P.toData.cfg y).f
  H := (P.toData.cfg y).H
  F := fun q => if q = 0 then fr y P.f0 q else if q = 2 then fr y P.c2 q else 0
  t := (P.toData.cfg y).t
  ε := (P.toData.cfg y).ε
  O := (P.toData.cfg y).O
  Λ := 1

theorem F_0 : (P.cfgA y).F 0 = fr y P.f0 0 := rfl
theorem F_2 : (P.cfgA y).F 2 = fr y P.c2 2 := rfl
theorem F_z {q : ℕ} (h0 : q ≠ 0) (h2 : q ≠ 2) : (P.cfgA y).F q = 0 := by
  show (if q = 0 then fr y P.f0 q else if q = 2 then fr y P.c2 q else 0) = 0
  rw [if_neg h0, if_neg h2]
theorem F_alt (q : ℕ) : Alt ((P.cfgA y).F q) := by
  show Alt (if q = 0 then fr y P.f0 q else if q = 2 then fr y P.c2 q else 0)
  split_ifs
  · exact fr_alt _ _ _
  · exact fr_alt _ _ _
  · intro v σ; simp

theorem at0 : fr y P.f0 0 ![] = val y P.c0 := by
  have h1 : vs (![] : Fin 0 → Fin 6) = 1 := by unfold vs; rw [Matrix.det_isEmpty]; rfl
  have h2 : mask (![] : Fin 0 → Fin 6) = 0 := by simp [mask]
  unfold fr frm; rw [h1, h2]
  show ((1 : ℤ) : ℝ) * val y P.c0 = _
  push_cast; ring

theorem at2' (L) (i) : fr y L 2 (W2 i) = val y (E2 L (W2 i 0) (W2 i 1)) := by
  rw [← at2]; exact congrArg _ (Data.idx2 i)

/-! ## Values of the polynomials -/

theorem ev_00 (s : ℤ) : ev y (P.a00 s) = (s : ℝ) * nsq (fr y P.f0 0) := by
  unfold a00; rw [ev_pr, ev_nil, nsq0 _ ![], at0]; ring
theorem ev_22 (s : ℤ) : ev y (P.a22 s) = (s : ℝ) * nsq (fr y P.c2 2) := by
  unfold a22 nsq; rw [ev_big1, ip2s (fr_alt _ _ _) (fr_alt _ _ _)]
  simp only [at2', DatA.F2]

theorem ev_aL1 (h0 : y 0 = 1) : ev y P.aL1
    = 4 - val y P.t1 - val y P.t2 + (nsq (fr y P.f0 0) + nsq (fr y P.c2 2)) := by
  unfold aL1; rw [ev_app, ev_app, ev_00, ev_22, ev_cons, ev_pr, ev_pr, val_one y h0, ev_nil]
  simp only [h0]; push_cast; ring
theorem ev_aL2 (h0 : y 0 = 1) : ev y P.aL2 = 3 * val y P.t1 + 3 * val y P.t2 + 2 * nsq (fr y P.cH 3)
      - 5 * nsq (fr y P.f0 0) - 3 * nsq (fr y P.c2 2) := by
  unfold aL2; rw [ev_app, ev_app, ev_app, Data.ev_HH, ev_00, ev_22, ev_pr, ev_pr, val_one y h0, ev_nil]
  push_cast; ring

theorem ev_aE (h0 : y 0 = 1) (x z) : ev y (P.aE x z) = 4 * ric (P.cfgA y).f x z
    - 2 * cip (fr y P.cH 3) (fr y P.cH 3) x z - 2 * cip (fr y P.c2 2) (fr y P.c2 2) x z
    + if x = z then val y P.t1 * (if x ∈ P.I1 then -1 else 1) + val y P.t2 * (if x ∈ P.I2 then -1 else 1)
      + (nsq (fr y P.f0 0) + nsq (fr y P.c2 2)) else 0 := by
  have a2 : cip (fr y P.c2 2) (fr y P.c2 2) x z = ∑ a, val y (P.F2 x a) * val y (P.F2 z a) := by
    rw [cip2']; simp only [at2, DatA.F2]
  have a3 : cip (fr y P.cH 3) (fr y P.cH 3) x z = 1 / 2 * ∑ a, ∑ b, val y (P.H x a b) * val y (P.H z a b) := by
    rw [cip3']; simp only [at3, Data.H]
  have ef : ∀ a b c, (P.cfgA y).f a b c = val y (P.f a b c) := fun _ _ _ => rfl
  unfold aE
  rw [ev_app, ev_app, ev_app, ev_app, ev_app, ev_big2, ev_big2, ev_big2, ev_big2, ev_big1, a2, a3]
  unfold ric
  simp only [ef]
  by_cases h : x = z
  · rw [if_pos h, if_pos h, ev_app, ev_app, ev_00, ev_22, ev_pr, ev_pr, val_one y h0, ev_nil]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg h, if_neg h, ev_nil]; push_cast; ring

theorem ev_aD (a b c) : ev y (P.aD a b c) = dext (P.toData.cfg y).f (fr y P.c2 2) ![a, b, c] := by
  rw [dext_two (P.toData.f_anti y)]; unfold aD; rw [ev_big, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [ev_pr, ev_nil, at2, Data.cfg_f, DatA.F2]; push_cast; ring

theorem ev_aB2 (h12 : P.I1 ≠ P.I2) (h0 : y 0 = 1) (i) : ev y (P.aB2 i) = dext (P.toData.cfg y).f (fr y P.c2 2) (W3 i)
    - (wedge (fr y P.cH 3) (fr y P.f0 0) : Ten 6 (3 + 0)) (W3 i) - (P.toData.cfg y).src 3 (W3 i) := by
  have k1 : dext (P.toData.cfg y).f (fr y P.c2 2) (W3 i) = _ := congrArg _ (Data.idx3 i)
  have k2 : (wedge (fr y P.cH 3) (fr y P.f0 0) : Ten 6 (3 + 0)) (W3 i) = _ := wedge0 (fr_alt _ _ _) _ _
  unfold aB2; rw [ev_app, ev_app, k1, k2, P.toData.src_at' y h12 h0 _ (mono3 i), ev_aD, ev_pr, ev_nil, at3', at0]
  unfold Data.H; push_cast; ring

theorem ev_aW (a b c d e) : ev y (P.aW a b c d e) = wedge (fr y P.cH 3) (fr y P.c2 2) ![a, b, c, d, e] := by
  rw [wedge_three_two (n := 6) (fr_alt _ _ _) (fr_alt _ _ _)]; unfold aW
  simp only [ev_pr, ev_nil, at3, at2, Data.H, DatA.F2]; push_cast; ring

theorem ev_aKB (i j) : ev y (P.aKB i j) = 2 * (-(1 / 2) * (∑ a, ∑ b, (P.toData.cfg y).f i a b * fr y P.cH 3 ![a, b, j])
      + 1 / 2 * (fr y P.f0 0 ![] * fr y P.c2 2 ![i, j])
    - (-(1 / 2) * (∑ a, ∑ b, (P.toData.cfg y).f j a b * fr y P.cH 3 ![a, b, i])
      + 1 / 2 * (fr y P.f0 0 ![] * fr y P.c2 2 ![j, i]))) := by
  unfold aKB; rw [ev_app, ev_app, ev_big2, ev_big2, ev_pr, ev_pr, ev_nil, at0]
  simp only [at3, at2, Data.cfg_f, Data.H, DatA.F2]; push_cast; ring

theorem ev_aKC (i) : ev y (P.aKC i) = ∑ a, ∑ b, (P.toData.cfg y).f i a b * fr y P.c2 2 ![a, b] := by
  unfold aKC; rw [ev_big2]; simp only [at2, Data.cfg_f, DatA.F2]; push_cast; ring

end DatA
end QGdSs6
#print axioms QGdSs6.DatA.ev_aE
#print axioms QGdSs6.DatA.ev_aB2
#print axioms QGdSs6.fluxB_A
