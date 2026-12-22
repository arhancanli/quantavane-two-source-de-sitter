import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort

/-! # Type II supergravity on group manifolds with constant fluxes and smeared sources: definitions

`n = 10 - d` is the internal dimension, `e_0, …, e_{n-1}` an orthonormal left-invariant frame.
Equation numbers refer to Section 2 of the paper. Nothing is proved in this file. -/

noncomputable section
namespace QGdS
open Finset

/-- A tensor of rank `q` with constant components `A (a₁, …, a_q)` in the frame. -/
abbrev Ten (n q : ℕ) := (Fin q → Fin n) → ℝ

variable {n p q m : ℕ}

/-- The sign of a permutation as a real number. -/
def sg (σ : Equiv.Perm (Fin q)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- `A` is a `q`-form: its components are antisymmetric. -/
def Alt (A : Ten n q) : Prop := ∀ v (σ : Equiv.Perm (Fin q)), A (v ∘ σ) = sg σ * A v

/-- Signed sum over all permutations of the indices (no factor `1/q!`). -/
def asym (T : Ten n q) : Ten n q := fun v => ∑ σ : Equiv.Perm (Fin q), sg σ * T (v ∘ σ)

/-- `(A ∧ B)_{a₁…} = (1/(p! q!)) ∑_σ sgn σ A_{σ…} B_{σ…}`. -/
def wedge (A : Ten n p) (B : Ten n q) : Ten n (p + q) := fun v =>
  1 / ((p.factorial : ℝ) * q.factorial) *
    asym (fun w => A (w ∘ Fin.castAdd q) * B (w ∘ Fin.natAdd p)) v

/-- Exterior derivative of a form `A` of degree `m+1`, from `de^a = -½ f^a_{bc} e^b ∧ e^c`:
`(dA)_{b c a₂…} = -(1/(2 m!)) ∑_σ sgn σ f^a_{bc} A_{a a₂ …}`. -/
def dext (f : Fin n → Fin n → Fin n → ℝ) (A : Ten n (m + 1)) : Ten n (2 + m) := fun v =>
  -(1 / (2 * (m.factorial : ℝ))) *
    asym (fun w => ∑ a, f a (w (Fin.castAdd m 0)) (w (Fin.castAdd m 1)) *
      A (Fin.cons a (w ∘ Fin.natAdd 2))) v

/-- Inner product of `q`-forms, `(1/q!) A_{a₁…} B_{a₁…}`, i.e. the sum over ordered components. -/
def ip (A B : Ten n q) : ℝ := 1 / (q.factorial : ℝ) * ∑ v, A v * B v

/-- `|A|²`. -/
def nsq (A : Ten n q) : ℝ := ip A A

/-- `⟨ι_x A, ι_y B⟩` for the frame vectors `e_x`, `e_y`. -/
def cip (A B : Ten n (m + 1)) (x y : Fin n) : ℝ :=
  1 / (m.factorial : ℝ) * ∑ v : Fin m → Fin n, A (Fin.cons x v) * B (Fin.cons y v)

/-- Ricci tensor of a left-invariant metric on a unimodular group, orthonormal frame,
`f a b c = f^a_{bc}`. -/
def ric (f : Fin n → Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  -(1 / 2) * ∑ a, ∑ c, f a x c * f c y a - 1 / 2 * ∑ a, ∑ c, f a x c * f a y c
    + 1 / 4 * ∑ b, ∑ c, f x b c * f y b c

/-- The form `vol_⊥ = e^{j₁} ∧ … ∧ e^{j_k}` for the directions `j₁ < … < j_k` not in `I`
(zero in all other degrees). -/
def perpVol (I : Finset (Fin n)) (k : ℕ) : Ten n k := fun v =>
  if h : (Iᶜ).card = k then
    Matrix.det (Matrix.of fun i l => if (Iᶜ).orderEmbOfFin h i = v l then (1 : ℝ) else 0) else 0

/-- Number of indices in `v` that are transverse to `I`. -/
def legs (I : Finset (Fin n)) (v : Fin q → Fin n) : ℕ := ∑ i, if v i ∈ I then 0 else 1

/-- The unknowns. A source set is labelled by the set `I` of internal frame directions along the
branes, so `9 - p_I = #Iᶜ`; every orthogonal family of source sets is a function `t`. -/
structure Config (n : ℕ) where
  /-- structure constants, `[e_b, e_c] = ∑_a f a b c e_a` -/
  f : Fin n → Fin n → Fin n → ℝ
  /-- the NSNS three-form -/
  H : Ten n 3
  /-- the internal RR forms `F_q` (`g_s` absorbed); only `q ≤ 6` matters -/
  F : (q : ℕ) → Ten n q
  /-- `t_I = g_s T₁₀^I/(p_I+1)`; zero if there is no source along `I` -/
  t : Finset (Fin n) → ℝ
  /-- orientation signs in the Bianchi identities -/
  ε : Finset (Fin n) → ℝ
  /-- the set along `I` contains an O-plane -/
  O : Finset (Fin n) → Prop
  /-- `R_{μν} = Λ g_{μν}` in the `d` external dimensions -/
  Λ : ℝ

namespace Config

/-- Source of degree `k` in the Bianchi identities, `∑_I ± t_I vol_{⊥I}`. -/
def src (D : Config n) (k : ℕ) : Ten n k := fun v => ∑ I, D.ε I * D.t I * perpVol I k v

/-- `∑_q |F_q|²`. -/
def F2 (D : Config n) : ℝ := ∑ q ∈ range 7, nsq (D.F q)

/-- Everything except `dH = 0` and the flux equations. -/
structure Core (D : Config n) : Prop where
  /-- antisymmetry of the bracket -/
  anti : ∀ a b c, D.f a b c = -D.f a c b
  /-- Jacobi identity -/
  jac : ∀ e a b c, ∑ u, (D.f u a b * D.f e u c + D.f u b c * D.f e u a + D.f u c a * D.f e u b) = 0
  /-- unimodularity -/
  unim : ∀ b, ∑ a, D.f a a b = 0
  altH : Alt D.H
  altF : ∀ q, Alt (D.F q)
  /-- type IIA (even `F_q`) or type IIB (odd `F_q`) -/
  type : (∀ q, Odd q → D.F q = 0) ∨ (∀ q, Even q → D.F q = 0)
  sign : ∀ I, D.ε I ^ 2 = 1
  /-- no space-filling 9-brane charge -/
  t9 : D.t univ = 0
  /-- sets without O-planes contribute negatively -/
  dbrane : ∀ I, ¬ D.O I → D.t I ≤ 0
  /-- O-plane projections: `f` even, `H` odd, `F_{8-p-2j}` of parity `(-1)^{9-p+j}` -/
  projf : ∀ I, D.O I → ∀ a b c, Odd (legs I ![a, b, c]) → D.f a b c = 0
  projH : ∀ I, D.O I → ∀ v, Even (legs I v) → D.H v = 0
  projF : ∀ I, D.O I → ∀ q (v : Fin q → Fin n) (j : ℤ), (q : ℤ) = (Iᶜ).card - 1 - 2 * j →
    Odd ((legs I v : ℤ) + (Iᶜ).card + j) → D.F q v = 0
  /-- equation (L1) -/
  L1 : 4 * D.Λ = ∑ I, D.t I - D.F2
  /-- equation (L2), with `p_I - 3 = 6 - #Iᶜ` -/
  L2 : 0 = ∑ I, (6 - ((Iᶜ).card : ℝ)) * D.t I + 2 * nsq D.H
    - ∑ q ∈ range 7, (5 - (q : ℝ)) * nsq (D.F q)
  /-- internal Einstein equation (Ein), polarised -/
  ein : ∀ x y, ric D.f x y = 1 / 2 * cip D.H D.H x y
    + 1 / 2 * ∑ m ∈ range 6, cip (D.F (m + 1)) (D.F (m + 1)) x y
    + if x = y then 1 / 2 * ∑ I, (if x ∈ I then D.t I else 0) - 1 / 4 * (∑ I, D.t I + D.F2) else 0
  /-- Bianchi identities `dF_q - H ∧ F_{q-2} = ∑ ± t_I vol_{⊥I}`, `q = 0, …, 5` -/
  bi0 : ∀ v, 0 = D.src 1 v
  bi1 : ∀ v, dext D.f (D.F 1) v = D.src 2 v
  bi2 : ∀ v, dext D.f (D.F 2) v - wedge D.H (D.F 0) v = D.src 3 v
  bi3 : ∀ v, dext D.f (D.F 3) v - wedge D.H (D.F 1) v = D.src 4 v
  bi4 : ∀ v, dext D.f (D.F 4) v - wedge D.H (D.F 2) v = D.src 5 v
  bi5 : ∀ v, dext D.f (D.F 5) v - wedge D.H (D.F 3) v = D.src 6 v

/-- A solution: all equations. The flux equations say that `½|H+dB|² + ½∑|F_q + B∧F_{q-2} + dC - H∧C|²`
is stationary under left-invariant variations `B` and `C`. -/
structure IsSolution (D : Config n) : Prop extends Core D where
  dH : ∀ v, dext D.f D.H v = 0
  fluxB : ∀ B : Ten n 2, Alt B →
    ip (dext D.f B) D.H + ∑ q ∈ range 5, ip (wedge B (D.F q)) (D.F (2 + q)) = 0
  fluxC0 : ip D.H (D.F 3) = 0
  fluxC : ∀ m (C : Ten n (m + 1)), Alt C →
    ip (dext D.f C) (D.F (2 + m)) - ip (wedge D.H C) (D.F (3 + (m + 1))) = 0

end Config
end QGdS
end
