import QGdSTwCmp
import QGdSTwPoly

/-! # Type IIB configurations given by tables; every equation as a polynomial

`Data` contains the ordered components of `f`, `H`, `F₁`, `F₃`, `F₅` as entries, two source sets `I1` (O-planes) and `I2`, their
charges and orientation signs. The polynomials `rJac, …, rC0` are the left-hand sides of all equations. -/

namespace QGdSTw
open Finset QGdS QGdSTo
set_option maxHeartbeats 1000000

structure Data where
  /-- components of `f^a`, `a = 0, …, 5` -/
  cf : Fin 6 → List (ℕ × Ent)
  cH : List (ℕ × Ent)
  c1 : List (ℕ × Ent)
  c3 : List (ℕ × Ent)
  c5 : List (ℕ × Ent)
  t1 : Ent
  t2 : Ent
  I1 : Finset (Fin 6)
  I2 : Finset (Fin 6)
  e1 : ℤ
  e2 : ℤ
  /-- `6 - #I2ᶜ` -/
  w2 : ℤ

namespace Data
variable (P : Data)

def f (a b c : Fin 6) : Ent := E2 (P.cf a) b c
def H (a b c : Fin 6) : Ent := E3 P.cH a b c
def F1 (a : Fin 6) : Ent := E1 P.c1 a
def F3 (a b c : Fin 6) : Ent := E3 P.c3 a b c
def F5 (a b c d e : Fin 6) : Ent := E5 P.c5 a b c d e

/-! ## The polynomials -/
/-- `s ∑_{a b} A a b * B a b` -/
def big2 (s : ℤ) (A B : Fin 6 → Fin 6 → Ent) : Mon := big 6 fun a => big 6 fun b => [pr s (A a b) (B a b)]
def rJac (e a b c : Fin 6) : Mon := big 6 fun u =>
  [pr 1 (P.f u a b) (P.f e u c), pr 1 (P.f u b c) (P.f e u a), pr 1 (P.f u c a) (P.f e u b)]
def rUn (b : Fin 6) : Mon := big 6 fun a => [pr 1 (P.f a a b) one]
def rHH (s : ℤ) : Mon := big 20 fun i => [pr s (P.H (W3 i 0) (W3 i 1) (W3 i 2)) (P.H (W3 i 0) (W3 i 1) (W3 i 2))]
def r11 (s : ℤ) : Mon := big 6 fun a => [pr s (P.F1 a) (P.F1 a)]
def r33 (s : ℤ) : Mon := big 20 fun i => [pr s (P.F3 (W3 i 0) (W3 i 1) (W3 i 2)) (P.F3 (W3 i 0) (W3 i 1) (W3 i 2))]
def r55 (s : ℤ) : Mon := big 6 fun i =>
  [pr s (P.F5 (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4)) (P.F5 (W5 i 0) (W5 i 1) (W5 i 2) (W5 i 3) (W5 i 4))]
def rL1 : Mon := [(4, 0, 0), pr (-1) P.t1 one, pr (-1) P.t2 one] ++ (P.r11 1 ++ (P.r33 1 ++ P.r55 1))
def rL2 : Mon := [pr 2 P.t1 one, pr P.w2 P.t2 one] ++ (P.rHH 2 ++ (P.r11 (-4) ++ P.r33 (-2)))
def rEin (x z : Fin 6) : Mon := big2 (-2) (fun a c => P.f a x c) (fun a c => P.f c z a) ++
  (big2 (-2) (fun a c => P.f a x c) (fun a c => P.f a z c) ++ (big2 1 (P.f x) (P.f z) ++
  (big2 (-1) (P.H x) (P.H z) ++ (big2 (-1) (P.F3 x) (P.F3 z) ++ ([pr (-2) (P.F1 x) (P.F1 z)] ++ ((big 15 fun i =>
    [pr (-2) (P.F5 x (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3)) (P.F5 z (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3))]) ++
    if x = z then [pr (if x ∈ P.I1 then -1 else 1) P.t1 one, pr (if x ∈ P.I2 then -1 else 1) P.t2 one] ++
      (P.r11 1 ++ (P.r33 1 ++ P.r55 1)) else []))))))
def rS {k : ℕ} (w : Fin k → Fin 6) : Mon := [pr (if univ.image w = P.I1ᶜ then -P.e1 else 0) P.t1 one,
  pr (if univ.image w = P.I2ᶜ then -P.e2 else 0) P.t2 one]
/-- exterior derivative of a three-form -/
def rd (A : Fin 6 → Fin 6 → Fin 6 → Ent) (a b c e : Fin 6) : Mon := big 6 fun u => [pr (-1) (P.f u a b) (A u c e),
  pr 1 (P.f u a c) (A u b e), pr (-1) (P.f u a e) (A u b c), pr (-1) (P.f u b c) (A u a e), pr 1 (P.f u b e) (A u a c),
  pr (-1) (P.f u c e) (A u a b)]
def rB1 (i : Fin 15) : Mon := (big 6 fun u => [pr (-1) (P.f u (W2 i 0) (W2 i 1)) (P.F1 u)]) ++ P.rS (W2 i)
/-- `- H ∧ F₁` -/
def rw1 (a b c e : Fin 6) : Mon := [pr (-1) (P.H a b c) (P.F1 e), pr 1 (P.H a b e) (P.F1 c), pr (-1) (P.H a c e) (P.F1 b),
  pr 1 (P.H b c e) (P.F1 a)]
def rB3 (i : Fin 15) : Mon := P.rd P.F3 (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3) ++
  (P.rw1 (W4 i 0) (W4 i 1) (W4 i 2) (W4 i 3) ++ P.rS (W4 i))
def rB5 : Mon := (big 6 fun u => [pr (-1) (P.f u 0 1) (P.F5 u 2 3 4 5), pr 1 (P.f u 0 2) (P.F5 u 1 3 4 5),
    pr (-1) (P.f u 0 3) (P.F5 u 1 2 4 5), pr 1 (P.f u 0 4) (P.F5 u 1 2 3 5), pr (-1) (P.f u 0 5) (P.F5 u 1 2 3 4),
    pr (-1) (P.f u 1 2) (P.F5 u 0 3 4 5), pr 1 (P.f u 1 3) (P.F5 u 0 2 4 5), pr (-1) (P.f u 1 4) (P.F5 u 0 2 3 5),
    pr 1 (P.f u 1 5) (P.F5 u 0 2 3 4), pr (-1) (P.f u 2 3) (P.F5 u 0 1 4 5), pr 1 (P.f u 2 4) (P.F5 u 0 1 3 5),
    pr (-1) (P.f u 2 5) (P.F5 u 0 1 3 4), pr (-1) (P.f u 3 4) (P.F5 u 0 1 2 5), pr 1 (P.f u 3 5) (P.F5 u 0 1 2 4),
    pr (-1) (P.f u 4 5) (P.F5 u 0 1 2 3)]) ++
  [pr (-1) (P.H 0 1 2) (P.F3 3 4 5), pr 1 (P.H 0 1 3) (P.F3 2 4 5), pr (-1) (P.H 0 1 4) (P.F3 2 3 5),
    pr 1 (P.H 0 1 5) (P.F3 2 3 4), pr (-1) (P.H 0 2 3) (P.F3 1 4 5), pr 1 (P.H 0 2 4) (P.F3 1 3 5),
    pr (-1) (P.H 0 2 5) (P.F3 1 3 4), pr (-1) (P.H 0 3 4) (P.F3 1 2 5), pr 1 (P.H 0 3 5) (P.F3 1 2 4),
    pr (-1) (P.H 0 4 5) (P.F3 1 2 3), pr 1 (P.H 1 2 3) (P.F3 0 4 5), pr (-1) (P.H 1 2 4) (P.F3 0 3 5),
    pr 1 (P.H 1 2 5) (P.F3 0 3 4), pr 1 (P.H 1 3 4) (P.F3 0 2 5), pr (-1) (P.H 1 3 5) (P.F3 0 2 4),
    pr 1 (P.H 1 4 5) (P.F3 0 2 3), pr (-1) (P.H 2 3 4) (P.F3 0 1 5), pr 1 (P.H 2 3 5) (P.F3 0 1 4),
    pr (-1) (P.H 2 4 5) (P.F3 0 1 3), pr 1 (P.H 3 4 5) (P.F3 0 1 2)]
/-- `⟨X, ι_j ι_i F₅⟩` for a three-form `X` -/
def ri2 (s : ℤ) (X : Fin 6 → Fin 6 → Fin 6 → Ent) (i j : Fin 6) : Mon := big 20 fun k =>
  [pr s (X (W3 k 0) (W3 k 1) (W3 k 2)) (P.F5 i j (W3 k 0) (W3 k 1) (W3 k 2))]
def rKB (i j : Fin 6) : Mon := big2 (-1) (P.f i) (fun a b => P.H a b j) ++
  ((big 6 fun b => [pr 1 (P.F1 b) (P.F3 i j b)]) ++ (P.ri2 1 P.F3 i j ++ (big2 1 (P.f j) (fun a b => P.H a b i) ++
  ((big 6 fun b => [pr (-1) (P.F1 b) (P.F3 j i b)]) ++ P.ri2 (-1) P.F3 j i))))
def rK1 (i j : Fin 6) : Mon := big2 (-1) (P.f i) (fun a b => P.F3 a b j) ++
  (P.ri2 (-1) P.H i j ++ (big2 1 (P.f j) (fun a b => P.F3 a b i) ++ P.ri2 1 P.H j i))
def rK3 (i j k l : Fin 6) : Mon := big2 1 (P.f i) (fun a b => P.F5 a b j k l) ++
  (big2 (-1) (P.f j) (fun a b => P.F5 a b i k l) ++ (big2 (-1) (P.f k) (fun a b => P.F5 a b j i l) ++
   big2 (-1) (P.f l) (fun a b => P.F5 a b j k i)))
def rC0 : Mon := big 20 fun i => [pr 1 (P.H (W3 i 0) (W3 i 1) (W3 i 2)) (P.F3 (W3 i 0) (W3 i 1) (W3 i 2))]

/-! ## The configuration -/
variable (y : ℕ → ℝ)

/-- a form with the given table -/
noncomputable def fr (L : List (ℕ × Ent)) (k : ℕ) : Ten 6 k := frm (fun m => val y (look L m)) k

/-- The configuration, `Λ = 1`. -/
noncomputable def cfg : Config 6 where
  f := fun a b c => val y (P.f a b c)
  H := fr y P.cH 3
  F := fun q => if q = 1 then fr y P.c1 q else if q = 3 then fr y P.c3 q else if q = 5 then fr y P.c5 q else 0
  t := fun I => (if I = P.I1 then val y P.t1 else 0) + (if I = P.I2 then val y P.t2 else 0)
  ε := fun I => if I = P.I1 then (P.e1 : ℝ) else if I = P.I2 then (P.e2 : ℝ) else 1
  O := fun I => I = P.I1
  Λ := 1

theorem at1 (L) (a : Fin 6) : fr y L 1 ![a] = val y (E1 L a) := frm1z _ _
theorem at2 (L) (a b : Fin 6) : fr y L 2 ![a, b] = val y (E2 L a b) := by
  unfold fr E2; rw [frm2z, val_scE]
theorem at3 (L) (a b c : Fin 6) : fr y L 3 ![a, b, c] = val y (E3 L a b c) := by
  unfold fr E3; rw [frm3z, val_scE]
theorem at5 (L) (a b c d e : Fin 6) : fr y L 5 ![a, b, c, d, e] = val y (E5 L a b c d e) := by
  unfold fr E5; rw [frm5z, val_scE]
theorem fr_alt (L k) : Alt (fr y L k) := frm_alt _ _

theorem F_1 : (P.cfg y).F 1 = fr y P.c1 1 := rfl
theorem F_3 : (P.cfg y).F 3 = fr y P.c3 3 := rfl
theorem F_5 : (P.cfg y).F 5 = fr y P.c5 5 := rfl
theorem F_z {q : ℕ} (h1 : q ≠ 1) (h3 : q ≠ 3) (h5 : q ≠ 5) : (P.cfg y).F q = 0 := by
  show (if q = 1 then fr y P.c1 q else if q = 3 then fr y P.c3 q else if q = 5 then fr y P.c5 q else 0) = 0
  rw [if_neg h1, if_neg h3, if_neg h5]
theorem F_alt (q : ℕ) : Alt ((P.cfg y).F q) := by
  show Alt (if q = 1 then fr y P.c1 q else if q = 3 then fr y P.c3 q else if q = 5 then fr y P.c5 q else 0)
  split_ifs
  · exact fr_alt _ _ _
  · exact fr_alt _ _ _
  · exact fr_alt _ _ _
  · intro v σ; simp

theorem f_anti (a b c) : (P.cfg y).f a b c = -(P.cfg y).f a c b := by
  show val y (E2 (P.cf a) b c) = -val y (E2 (P.cf a) c b)
  rw [← at2, ← at2, (fr_alt y _ 2).two]

theorem sum_t (g : Finset (Fin 6) → ℝ) :
    ∑ I, (P.cfg y).t I * g I = val y P.t1 * g P.I1 + val y P.t2 * g P.I2 := by
  show ∑ I, ((if I = P.I1 then val y P.t1 else 0) + (if I = P.I2 then val y P.t2 else 0)) * g I = _
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem src_eq (h12 : P.I1 ≠ P.I2) (k : ℕ) (v) : (P.cfg y).src k v
    = val y P.t1 * (P.e1 * perpVol P.I1 k v) + val y P.t2 * (P.e2 * perpVol P.I2 k v) := by
  have := P.sum_t y (fun I => (if I = P.I1 then (P.e1 : ℝ) else if I = P.I2 then (P.e2 : ℝ) else 1) * perpVol I k v)
  simp only [if_true, if_neg h12.symm] at this
  rw [← this]
  show ∑ I, (if I = P.I1 then (P.e1 : ℝ) else if I = P.I2 then (P.e2 : ℝ) else 1) * (P.cfg y).t I * perpVol I k v = _
  exact sum_congr rfl fun I _ => by ring

theorem src_at' (h12 : P.I1 ≠ P.I2) (h0 : y 0 = 1) {k : ℕ} (w : Fin k → Fin 6) (hw : StrictMono w) :
    (P.cfg y).src k w = -ev y (P.rS w) := by
  rw [P.src_eq y h12, pv_at _ _ hw, pv_at _ _ hw]
  unfold rS; rw [ev_pr, ev_pr, val_one y h0, ev_nil]
  split_ifs <;> push_cast <;> ring

theorem src_z (h12 : P.I1 ≠ P.I2) {k : ℕ} (h1 : (P.I1ᶜ).card ≠ k) (h2 : (P.I2ᶜ).card ≠ k) (v) : (P.cfg y).src k v = 0 := by
  rw [P.src_eq y h12, Torus.pv_deg h1, Torus.pv_deg h2]; simp

theorem src_alt (h12 : P.I1 ≠ P.I2) (k : ℕ) : Alt ((P.cfg y).src k) := by
  intro v σ
  rw [P.src_eq y h12, P.src_eq y h12, Torus.pv_alt P.I1 k, Torus.pv_alt P.I2 k]; ring

end Data
end QGdSTw
#print axioms QGdSTw.Data.src_at'
