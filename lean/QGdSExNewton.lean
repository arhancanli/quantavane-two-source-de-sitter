import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # An exact real solution of the twelve equations with O5- and O7-planes

A Newton argument for systems of quadratic equations with integer coefficients: three finite integer checks, done by
the kernel, give an exact real zero near an integer centre (contraction mapping principle on a box). -/

namespace QGdSEx
open Finset

variable {n : ℕ}

/-- A quadratic form as a list of monomials `(m, k, l)`, meaning `m x_k x_l`. -/
abbrev Quad (n : ℕ) := List (ℤ × Fin n × Fin n)

/-- value at a real point -/
noncomputable def qf (L : Quad n) (x : Fin n → ℝ) : ℝ := (L.map fun e => (e.1 : ℝ) * x e.2.1 * x e.2.2).sum
/-- value at an integer point -/
def qz (L : Quad n) (x : Fin n → ℤ) : ℤ := (L.map fun e => e.1 * x e.2.1 * x e.2.2).sum
/-- partial derivative number `p` at an integer point -/
def jz (L : Quad n) (x : Fin n → ℤ) (p : Fin n) : ℤ :=
  (L.map fun e => e.1 * ((if e.2.2 = p then x e.2.1 else 0) + (if e.2.1 = p then x e.2.2 else 0))).sum
/-- sum of the absolute values of the coefficients -/
def wt (L : Quad n) : ℤ := (L.map fun e => |e.1|).sum

theorem qf_cast (L : Quad n) (X : Fin n → ℤ) : qf L (fun i => (X i : ℝ)) = (qz L X : ℝ) := by
  induction L with
  | nil => simp [qf, qz]
  | cons e L ih =>
    have h1 : qf (e :: L) (fun i => (X i : ℝ)) = (e.1 : ℝ) * X e.2.1 * X e.2.2 + qf L (fun i => (X i : ℝ)) := by
      simp [qf]
    have h2 : qz (e :: L) X = e.1 * X e.2.1 * X e.2.2 + qz L X := by simp [qz]
    rw [h1, h2, ih]; push_cast; ring

theorem qf_sub (L : Quad n) (X : Fin n → ℤ) {r M : ℝ} (x y : Fin n → ℝ) (hx : ∀ i, |x i - X i| ≤ r)
    (hy : ∀ i, |y i - X i| ≤ r) (hM : ∀ i, |x i - y i| ≤ M) :
    |qf L x - qf L y - ∑ p, (jz L X p : ℝ) * (x p - y p)| ≤ 2 * r * M * (wt L : ℝ) := by
  induction L with
  | nil => simp [qf, jz, wt]
  | cons e L ih =>
    have a1 : ∀ z, qf (e :: L) z = (e.1 : ℝ) * z e.2.1 * z e.2.2 + qf L z := fun z => by simp [qf]
    have a2 : wt (e :: L) = |e.1| + wt L := by simp [wt]
    have a3 : ∀ p, jz (e :: L) X p = e.1 * ((if e.2.2 = p then X e.2.1 else 0)
        + (if e.2.1 = p then X e.2.2 else 0)) + jz L X p := fun p => by simp [jz]
    have a4 : ∑ p, (jz (e :: L) X p : ℝ) * (x p - y p) = (e.1 : ℝ) * (X e.2.1 * (x e.2.2 - y e.2.2)
        + X e.2.2 * (x e.2.1 - y e.2.1)) + ∑ p, (jz L X p : ℝ) * (x p - y p) := by
      have : ∀ p, (jz (e :: L) X p : ℝ) * (x p - y p)
          = ((if e.2.2 = p then (e.1 : ℝ) * X e.2.1 * (x p - y p) else 0)
          + (if e.2.1 = p then (e.1 : ℝ) * X e.2.2 * (x p - y p) else 0))
          + (jz L X p : ℝ) * (x p - y p) := by
        intro p
        rw [a3]
        by_cases h1 : e.2.2 = p <;> by_cases h2 : e.2.1 = p <;> simp only [h1, h2, if_true, if_false] <;>
          push_cast <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, if_true]; ring
    rw [a1, a1, a2, a4]
    have hr : 0 ≤ r := (abs_nonneg _).trans (hx e.2.1)
    have k1 : |(x e.2.1 - X e.2.1) * (x e.2.2 - y e.2.2)| ≤ r * M := by
      rw [abs_mul]; exact mul_le_mul (hx _) (hM _) (abs_nonneg _) hr
    have k2 : |(y e.2.2 - X e.2.2) * (x e.2.1 - y e.2.1)| ≤ r * M := by
      rw [abs_mul]; exact mul_le_mul (hy _) (hM _) (abs_nonneg _) hr
    have k3 : |(e.1 : ℝ) * ((x e.2.1 - X e.2.1) * (x e.2.2 - y e.2.2)
        + (y e.2.2 - X e.2.2) * (x e.2.1 - y e.2.1))| ≤ |(e.1 : ℝ)| * (r * M + r * M) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 k2)) (abs_nonneg _)
    have k4 := (abs_add_le _ _).trans (add_le_add k3 ih)
    refine le_trans (le_of_eq ?_) (k4.trans (le_of_eq ?_))
    · congr 1; ring
    · push_cast; ring

/-- **Newton's method, integer form.** `c + L(y) = 0` has a real solution within `ρ` of the integer point `X`, if
`C/S` is an approximate inverse of the Jacobian at `X` and three integer conditions hold. -/
theorem newton (L : Fin n → Quad n) (c X : Fin n → ℤ) (C D : Fin n → Fin n → ℤ) (S ρ δ : ℤ)
    (hS : 0 < S) (hρ : 0 < ρ) (hδ : δ ≠ 0)
    (h1 : ∀ i, 2 * |∑ j, C i j * (c j + qz (L j) X)| ≤ S * ρ)
    (h2 : ∀ i, 2 * (∑ p, |(if i = p then S else 0) - ∑ j, C i j * jz (L j) X p|
      + ∑ j, |C i j| * (2 * ρ * wt (L j))) ≤ S)
    (h3 : ∀ k j, ∑ i, D k i * C i j = if k = j then δ else 0) :
    ∃ y : Fin n → ℝ, (∀ i, |y i - X i| ≤ ρ) ∧ ∀ j, (c j : ℝ) + qf (L j) y = 0 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℝ) → (Fin n → ℝ),
      ∀ y i, g y i = y i - (∑ j, (C i j : ℝ) * ((c j : ℝ) + qf (L j) y)) / S := ⟨_, fun _ _ => rfl⟩
  have lip : ∀ x y : Fin n → ℝ, (∀ i, |x i - X i| ≤ (ρ : ℝ)) → (∀ i, |y i - X i| ≤ (ρ : ℝ)) →
      ∀ M : ℝ, (∀ i, |x i - y i| ≤ M) → ∀ i, |g x i - g y i| ≤ 1 / 2 * M := by
    intro x y hx hy M hM i
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i)
    obtain ⟨T, hT⟩ : ∃ T : Fin n → ℤ, ∀ p, T p = (if i = p then S else 0) - ∑ j, C i j * jz (L j) X p :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : Fin n → ℝ, ∀ j, E j = qf (L j) x - qf (L j) y
        - ∑ p, (jz (L j) X p : ℝ) * (x p - y p) := ⟨_, fun _ => rfl⟩
    have key : (S : ℝ) * (g x i - g y i) = ∑ p, (T p : ℝ) * (x p - y p) - ∑ j, (C i j : ℝ) * E j := by
      have t1 : ∑ p, (T p : ℝ) * (x p - y p) = S * (x i - y i)
          - ∑ j, (C i j : ℝ) * ∑ p, (jz (L j) X p : ℝ) * (x p - y p) := by
        have : ∀ p, (T p : ℝ) * (x p - y p) = (if i = p then (S : ℝ) * (x p - y p) else 0)
            - ∑ j, (C i j : ℝ) * ((jz (L j) X p : ℝ) * (x p - y p)) := by
          intro p
          rw [hT]; push_cast; rw [sub_mul, sum_mul]
          congr 1
          · split_ifs <;> simp
          · exact sum_congr rfl fun j _ => by ring
        simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
        rw [sum_comm]; simp only [mul_sum]
      have t2 : ∑ j, (C i j : ℝ) * E j = ∑ j, (C i j : ℝ) * ((c j : ℝ) + qf (L j) x)
          - ∑ j, (C i j : ℝ) * ((c j : ℝ) + qf (L j) y)
          - ∑ j, (C i j : ℝ) * ∑ p, (jz (L j) X p : ℝ) * (x p - y p) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [hE]; ring
      rw [t1, t2, hg, hg]; field_simp; ring
    have b1 : |∑ p, (T p : ℝ) * (x p - y p)| ≤ (∑ p, |(T p : ℝ)|) * M := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM p) (abs_nonneg _)
    have b2 : |∑ j, (C i j : ℝ) * E j| ≤ (∑ j, |(C i j : ℝ)| * (2 * ρ * (wt (L j) : ℝ))) * M := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have := qf_sub (L j) X x y hx hy hM
      rw [← hE] at this
      calc _ ≤ |(C i j : ℝ)| * (2 * ρ * M * (wt (L j) : ℝ)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    have b3 : 2 * (∑ p, |(T p : ℝ)| + ∑ j, |(C i j : ℝ)| * (2 * ρ * (wt (L j) : ℝ))) ≤ S := by
      have := h2 i
      simp only [← hT] at this
      exact_mod_cast this
    have b4 : |(S : ℝ) * (g x i - g y i)| ≤ S * (1 / 2 * M) := by
      rw [key, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      refine (add_le_add b1 b2).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right b3 hM0]
    rw [abs_mul, abs_of_pos hS'] at b4
    exact le_of_mul_le_mul_left b4 hS'
  have g0 : ∀ i, |g (fun i => (X i : ℝ)) i - X i| ≤ 1 / 2 * ρ := by
    intro i
    have e : (S : ℝ) * (g (fun i => (X i : ℝ)) i - X i)
        = -((∑ j, C i j * (c j + qz (L j) X) : ℤ) : ℝ) := by
      rw [hg]; simp only [qf_cast]; push_cast; field_simp; ring
    have h : 2 * |((∑ j, C i j * (c j + qz (L j) X) : ℤ) : ℝ)| ≤ S * ρ := by exact_mod_cast h1 i
    have : |(S : ℝ) * (g (fun i => (X i : ℝ)) i - X i)| ≤ S * (1 / 2 * ρ) := by
      rw [e, abs_neg]; linarith
    rw [abs_mul, abs_of_pos hS'] at this
    exact le_of_mul_le_mul_left this hS'
  obtain ⟨s, hs⟩ : ∃ s : Set (Fin n → ℝ), s = Metric.closedBall (fun i => (X i : ℝ)) (ρ : ℝ) := ⟨_, rfl⟩
  have ms : ∀ y, y ∈ s ↔ ∀ i, |y i - X i| ≤ (ρ : ℝ) := by
    intro y; rw [hs, Metric.mem_closedBall, dist_pi_le_iff hρ'.le]; simp only [Real.dist_eq]
  have hX : (fun i => (X i : ℝ)) ∈ s := (ms _).2 fun i => by simp [hρ'.le]
  have maps : Set.MapsTo g s s := by
    intro y hy
    rw [ms] at hy ⊢
    intro i
    have a1 := lip y (fun i => (X i : ℝ)) hy ((ms _).1 hX) ρ hy i
    calc |g y i - X i| = |(g y i - g (fun i => (X i : ℝ)) i) + (g (fun i => (X i : ℝ)) i - X i)| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / 2 * ρ + 1 / 2 * ρ := add_le_add a1 (g0 i)
      _ = ρ := by ring
  have con : ContractingWith (1 / 2 : NNReal) (maps.restrict g s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    push_cast
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    exact lip x.1 y.1 ((ms _).1 x.2) ((ms _).1 y.2) _ (fun i => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist x.1 y.1 i) i
  have hc : IsComplete s := by rw [hs]; exact Metric.isClosed_closedBall.isComplete
  obtain ⟨y, hy, hf, -⟩ := con.exists_fixedPoint' hc maps hX (edist_ne_top _ _)
  refine ⟨y, (ms y).1 hy, fun k => ?_⟩
  have z : ∀ i, ∑ j, (C i j : ℝ) * ((c j : ℝ) + qf (L j) y) = 0 := by
    intro i
    have h := hg y i
    rw [show g y = y from hf] at h
    have : (∑ j, (C i j : ℝ) * ((c j : ℝ) + qf (L j) y)) / S = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hS'.ne'
  have w : (δ : ℝ) * ((c k : ℝ) + qf (L k) y) = 0 := by
    have w1 : ∑ i, (D k i : ℝ) * ∑ j, (C i j : ℝ) * ((c j : ℝ) + qf (L j) y) = 0 :=
      sum_eq_zero fun i _ => by rw [z i, mul_zero]
    simp only [mul_sum] at w1
    rw [sum_comm] at w1
    have w2 : ∀ j, ∑ i, (D k i : ℝ) * ((C i j : ℝ) * ((c j : ℝ) + qf (L j) y))
        = if k = j then (δ : ℝ) * ((c j : ℝ) + qf (L j) y) else 0 := by
      intro j
      have h : ((∑ i, D k i * C i j : ℤ) : ℝ) = if k = j then (δ : ℝ) else 0 := by
        rw [h3 k j]; split_ifs <;> simp
      simp only [← mul_assoc]
      rw [← sum_mul]; push_cast at h; rw [h]; split_ifs <;> simp
    simp only [w2, sum_ite_eq, mem_univ, if_true] at w1
    exact w1
  exact (mul_eq_zero.1 w).resolve_left (by exact_mod_cast hδ)

/-! The nine equations at the point of the paper. Variables in this order: `P Q R b φ h₁ h₂ a c`. -/

/-- quadratic parts of the nine equations -/
def eqL : Fin 9 → Quad 9 := ![
    [(1, 7, 2), (-1, 3, 8), (-1, 6, 4), (1, 4, 1), (-1, 4, 4), (-1, 7, 7), (-1, 8, 8)],
    [(1, 7, 2), (-1, 3, 8), (-1, 6, 4), (2, 4, 1), (1, 5, 5), (1, 6, 6), (-2, 4, 4), (-1, 7, 7), (-1, 8, 8)],
    [(1, 3, 5), (-1, 0, 6)],
    [(1, 3, 7), (1, 2, 8)],
    [(1, 4, 8), (-1, 3, 6), (-1, 0, 5)],
    [(1, 2, 2), (-1, 0, 0), (2, 0, 1), (-1, 1, 1), (-1, 5, 5), (-1, 7, 2), (1, 3, 8), (1, 6, 4), (1, 4, 4), (1, 8, 8)],
    [(1, 3, 3), (-1, 5, 5), (-1, 8, 8)],
    [(1, 0, 0), (-1, 1, 1), (2, 1, 2), (-1, 2, 2), (-1, 6, 6), (1, 4, 4), (1, 7, 7)],
    [(1, 1, 1), (-1, 0, 0), (2, 0, 2), (-1, 2, 2), (-1, 5, 5), (-1, 4, 1), (1, 7, 7)]]
/-- constants of the nine equations, times `10^10` -/
def eqc : Fin 9 → ℤ := ![-40000000000, 0, 0, 0, 0, 20000000000, -20000000000, 20000000000, 20000000000]
/-- centre, times `10^5` -/
def eqX : Fin 9 → ℤ := ![-154621, 128730, -450296, -424055, 578283, -160665, -440631, -388726, 366073]
/-- approximate inverse of the Jacobian at the centre, times `20000000` -/
def eqC : Fin 9 → Fin 9 → ℤ := ![
    ![-31, 30, 1, 30, 18, 24, 6, 5, -8],
    ![12, -11, -15, 28, 26, -19, -5, -8, -19],
    ![-191, 65, -46, -24, 22, -27, 74, -2, -54],
    ![-167, 19, -57, 27, -26, -17, 17, -44, -43],
    ![249, -42, 12, 57, 17, 38, -92, 58, 20],
    ![-56, 27, -29, 3, 24, 10, 33, -5, -4],
    ![-239, 9, -14, -49, -12, -60, 92, -71, -34],
    ![-191, 50, -44, -61, 0, -33, 83, -13, -58],
    ![169, -10, 53, -30, 41, 24, -33, 49, 48]]
/-- `409565994704851` times the exact inverse of `eqC` -/
def eqD : Fin 9 → Fin 9 → ℤ := ![
    ![-273540787053, 11437050943505, -7722706175359, -7380325197371, -11628300381525, 189019035424, -11598448951021, 6471633311835, -6352810912547],
    ![-614004834996, 22870752952406, -7662848963012, -7470171749122, -32409713543235, -5889711702273, -29572311943646, 6345208160032, -6628751469701],
    ![9278290708744, 195286916808, -477258136273, -3134827805556, -223906582570, -8695356286837, 3072701383094, 272592445777, 153044947416],
    ![-55871325189, 112318845416, 7519063804739, -7764823430666, -159123860725, 12353688702, -166957672591, -8675293872301, -8995470585283],
    ![3210458430740, 1187330207, 288562838724, 8808836524381, 7385748981529, 3073511839568, 8710088360120, -332341286016, 11698226415462],
    ![11920641376895, -11383253701263, -10732451174002, 7190858667579, 14469421724630, 6306430498503, 11812422801995, 9399632950051, 6070338414024],
    ![-122821204139, 41721082603, 113637367700, -17011077798151, 5800360385, 6533727203464, -37720738544, -49016450640, -14659090711871],
    ![-5855309495256, -22909915752025, 23182430382526, 311321002931, 23008764737691, -270854289213, 17616413080521, -15353530746838, 631285792549],
    ![-12254256788166, -6542138443535, 12352794698935, -95599799274, -2690435995586, 6706243757363, -177248865123, -15962914546784, -22299538342]]

theorem num1 : ∀ i, 2 * |∑ j, eqC i j * (eqc j + qz (eqL j) eqX)| ≤ 20000000 * 100 := by decide +kernel
theorem num2 : ∀ i, 2 * (∑ p, |(if i = p then 20000000 else 0) - ∑ j, eqC i j * jz (eqL j) eqX p|
    + ∑ j, |eqC i j| * (2 * 100 * wt (eqL j))) ≤ 20000000 := by decide +kernel
theorem num3 : ∀ k j, ∑ i, eqD k i * eqC i j = if k = j then 409565994704851 else 0 := by decide +kernel

/-- An exact real solution of the nine equations within `10⁻³` of the printed values. -/
theorem exists_nine : ∃ P Q R b φ h₁ h₂ a c : ℝ,
    (|P - (-154621 / 100000)| ≤ 1 / 1000 ∧ |Q - (128730 / 100000)| ≤ 1 / 1000 ∧ |R - (-450296 / 100000)| ≤ 1 / 1000 ∧ |b - (-424055 / 100000)| ≤ 1 / 1000 ∧ |φ - (578283 / 100000)| ≤ 1 / 1000 ∧ |h₁ - (-160665 / 100000)| ≤ 1 / 1000 ∧ |h₂ - (-440631 / 100000)| ≤ 1 / 1000 ∧ |a - (-388726 / 100000)| ≤ 1 / 1000 ∧ |c - (366073 / 100000)| ≤ 1 / 1000) ∧
    a * R - b * c - h₂ * φ + φ * Q - φ ^ 2 - a ^ 2 - c ^ 2 - 4 = 0 ∧
    a * R - b * c - h₂ * φ + 2 * φ * Q + h₁ ^ 2 + h₂ ^ 2 - 2 * φ ^ 2 - a ^ 2 - c ^ 2 = 0 ∧
    b * h₁ - P * h₂ = 0 ∧
    b * a + R * c = 0 ∧
    φ * c - b * h₂ - P * h₁ = 0 ∧
    R ^ 2 - P ^ 2 + 2 * P * Q - Q ^ 2 - h₁ ^ 2 - a * R + b * c + h₂ * φ + φ ^ 2 + c ^ 2 + 2 = 0 ∧
    b ^ 2 - h₁ ^ 2 - c ^ 2 - 2 = 0 ∧
    P ^ 2 - Q ^ 2 + 2 * Q * R - R ^ 2 - h₂ ^ 2 + φ ^ 2 + a ^ 2 + 2 = 0 ∧
    Q ^ 2 - P ^ 2 + 2 * P * R - R ^ 2 - h₁ ^ 2 - φ * Q + a ^ 2 + 2 = 0 := by
  obtain ⟨y, hb, h⟩ := newton eqL eqc eqX eqC eqD 20000000 100 409565994704851 (by norm_num) (by norm_num)
    (by norm_num) num1 num2 num3
  have e0 := h 0
  have b0 := abs_le.1 (hb 0)
  have e1 := h 1
  have b1 := abs_le.1 (hb 1)
  have e2 := h 2
  have b2 := abs_le.1 (hb 2)
  have e3 := h 3
  have b3 := abs_le.1 (hb 3)
  have e4 := h 4
  have b4 := abs_le.1 (hb 4)
  have e5 := h 5
  have b5 := abs_le.1 (hb 5)
  have e6 := h 6
  have b6 := abs_le.1 (hb 6)
  have e7 := h 7
  have b7 := abs_le.1 (hb 7)
  have e8 := h 8
  have b8 := abs_le.1 (hb 8)
  clear h hb
  simp only [qf, eqL, eqc, eqX, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at e0 b0 e1 b1 e2 b2 e3 b3 e4 b4 e5 b5 e6 b6 e7 b7 e8 b8
  push_cast at e0 b0 e1 b1 e2 b2 e3 b3 e4 b4 e5 b5 e6 b6 e7 b7 e8 b8
  refine ⟨y 0 / 100000, y 1 / 100000, y 2 / 100000, y 3 / 100000, y 4 / 100000, y 5 / 100000, y 6 / 100000, y 7 / 100000, y 8 / 100000, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith [b0.1, b0.2]
  · rw [abs_le]; constructor <;> linarith [b1.1, b1.2]
  · rw [abs_le]; constructor <;> linarith [b2.1, b2.2]
  · rw [abs_le]; constructor <;> linarith [b3.1, b3.2]
  · rw [abs_le]; constructor <;> linarith [b4.1, b4.2]
  · rw [abs_le]; constructor <;> linarith [b5.1, b5.2]
  · rw [abs_le]; constructor <;> linarith [b6.1, b6.2]
  · rw [abs_le]; constructor <;> linarith [b7.1, b7.2]
  · rw [abs_le]; constructor <;> linarith [b8.1, b8.2]
  · linear_combination (1 / 100000 ^ 2) * e0
  · linear_combination (1 / 100000 ^ 2) * e1
  · linear_combination (1 / 100000 ^ 2) * e2
  · linear_combination (1 / 100000 ^ 2) * e3
  · linear_combination (1 / 100000 ^ 2) * e4
  · linear_combination (1 / 100000 ^ 2) * e5
  · linear_combination (1 / 100000 ^ 2) * e6
  · linear_combination (1 / 100000 ^ 2) * e7
  · linear_combination (1 / 100000 ^ 2) * e8

end QGdSEx
#print axioms QGdSEx.exists_nine
