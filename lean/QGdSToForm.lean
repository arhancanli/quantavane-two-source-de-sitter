import QGdSExForm
import QGdSWedge
import Mathlib.LinearAlgebra.Vandermonde

/-! # Forms given by their ordered components

`frm c` is the `q`-form whose component along `e^{a₁} ∧ … ∧ e^{a_q}`, `a₁ < … < a_q`, is `c (2^{a₁} + … + 2^{a_q})`.
Inner products of forms are sums over ordered components. -/

namespace QGdSTo
open Finset QGdS QGdS.Torus QGdSEx

variable {n k m : ℕ}

/-- sign of the permutation that sorts `v`; `0` if two entries agree -/
def vs (v : Fin k → Fin n) : ℤ := (Matrix.vandermonde fun i => ((v i : ℕ) : ℤ)).det.sign
/-- the set of entries as a bit mask -/
def mask (v : Fin k → Fin n) : ℕ := ∑ i, 2 ^ (v i : ℕ)
/-- the form with ordered components `c` -/
def frm (c : ℕ → ℝ) (k : ℕ) : Ten n k := fun v => (vs v : ℝ) * c (mask v)

theorem vs_perm (v : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    vs (v ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * vs v := by
  have h : (Matrix.vandermonde fun i => (((v ∘ σ) i : ℕ) : ℤ))
      = (Matrix.vandermonde fun i => ((v i : ℕ) : ℤ)).submatrix σ id := rfl
  unfold vs
  rw [h, Matrix.det_permute, Int.sign_mul]
  congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> rfl

theorem frm_alt (c : ℕ → ℝ) (k : ℕ) : Alt (frm c k : Ten n k) := by
  intro v σ
  have h : mask (v ∘ σ) = mask v := Equiv.sum_comp σ (fun i => 2 ^ (v i : ℕ))
  unfold frm sg
  rw [vs_perm, h]; push_cast; ring

/-- `sz z x = z x` for `z = 0, 1, -1`, in a form that evaluates by computation -/
def sz (z : ℤ) (x : ℝ) : ℝ := if z = 1 then x else if z = -1 then -x else 0
/-- sign of `b - a` -/
def s2 (a b : ℕ) : ℤ := if a < b then 1 else if b < a then -1 else 0

theorem sz_eq {z : ℤ} (h : z = 1 ∨ z = -1 ∨ z = 0) (x : ℝ) : sz z x = (z : ℝ) * x := by
  rcases h with rfl | rfl | rfl <;> norm_num [sz]

theorem s2_eq (a b : ℕ) : ((b : ℤ) - a).sign = s2 a b := by
  unfold s2
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h]; exact Int.sign_eq_one_of_pos (by omega)
  · subst h; simp
  · rw [if_neg (by omega), if_pos h]; exact Int.sign_eq_neg_one_of_neg (by omega)

theorem s2_cases (a b : ℕ) : s2 a b = 1 ∨ s2 a b = -1 ∨ s2 a b = 0 := by
  unfold s2; split_ifs <;> simp

theorem tri_mul {x y : ℤ} (hx : x = 1 ∨ x = -1 ∨ x = 0) (hy : y = 1 ∨ y = -1 ∨ y = 0) :
    x * y = 1 ∨ x * y = -1 ∨ x * y = 0 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

/-- the component `(a, b)` -/
def e2 (c : ℕ → ℝ) (a b : Fin n) : ℝ := sz (s2 a b) (c (2 ^ (a : ℕ) + 2 ^ (b : ℕ)))
/-- the component `(a, b, d)` -/
def e3 (c : ℕ → ℝ) (a b d : Fin n) : ℝ :=
  sz (s2 a b * s2 a d * s2 b d) (c (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ)))
/-- the component `(a, b, d, e)` -/
def e4 (c : ℕ → ℝ) (a b d e : Fin n) : ℝ :=
  sz (s2 a b * s2 a d * s2 a e * (s2 b d * s2 b e) * s2 d e)
    (c (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ) + 2 ^ (e : ℕ)))

theorem frm_two (c : ℕ → ℝ) (a b : Fin n) : frm c 2 ![a, b] = e2 c a b := by
  have h : vs ![a, b] = s2 a b := by
    unfold vs; rw [Matrix.det_vandermonde, ← s2_eq]
    congr 1
    simp [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]
  have h' : mask ![a, b] = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) := by simp [mask, Fin.sum_univ_succ]
  unfold frm e2; rw [h, h', sz_eq (s2_cases _ _)]

theorem frm_three (c : ℕ → ℝ) (a b d : Fin n) : frm c 3 ![a, b, d] = e3 c a b d := by
  have h : vs ![a, b, d] = s2 a b * s2 a d * s2 b d := by
    unfold vs; rw [Matrix.det_vandermonde, ← s2_eq, ← s2_eq, ← s2_eq, ← Int.sign_mul, ← Int.sign_mul]
    congr 1
    simp [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]
  have h' : mask ![a, b, d] = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ) := by
    simp [mask, Fin.sum_univ_succ]; ring
  unfold frm e3; rw [h, h', sz_eq (tri_mul (tri_mul (s2_cases _ _) (s2_cases _ _)) (s2_cases _ _))]

theorem frm_four (c : ℕ → ℝ) (a b d e : Fin n) : frm c 4 ![a, b, d, e] = e4 c a b d e := by
  have h : vs ![a, b, d, e] = s2 a b * s2 a d * s2 a e * (s2 b d * s2 b e) * s2 d e := by
    unfold vs
    rw [Matrix.det_vandermonde, ← s2_eq, ← s2_eq, ← s2_eq, ← s2_eq, ← s2_eq, ← s2_eq, ← Int.sign_mul,
      ← Int.sign_mul, ← Int.sign_mul, ← Int.sign_mul, ← Int.sign_mul]
    congr 1
    simp [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]; ring
  have h' : mask ![a, b, d, e] = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ) + 2 ^ (e : ℕ) := by
    simp [mask, Fin.sum_univ_succ]; ring
  unfold frm e4
  rw [h, h', sz_eq (tri_mul (tri_mul (tri_mul (tri_mul (s2_cases _ _) (s2_cases _ _)) (s2_cases _ _))
    (tri_mul (s2_cases _ _) (s2_cases _ _))) (s2_cases _ _))]

/-! Inner products as sums over ordered components. -/

theorem ip_list {N : ℕ} (w : Fin N → Fin k → Fin n) (hm : ∀ i, StrictMono (w i))
    (hi : Function.Injective w) (ha : ∀ v : Fin k → Fin n, StrictMono v → ∃ i, v = w i)
    {A B : Ten n k} (hA : Alt A) (hB : Alt B) : ip A B = ∑ i, A (w i) * B (w i) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Fin N → Finset (Fin n), ∀ i, S i = (univ.image (w i))ᶜ := ⟨_, fun _ => rfl⟩
  have hc : ∀ i, ((S i)ᶜ).card = k := fun i => by
    rw [hS, compl_compl, card_image_of_injective _ (hm i).injective]; simp
  have hmem : ∀ i l, w i l ∈ (S i)ᶜ := fun i l => by
    rw [hS, compl_compl]; exact mem_image_of_mem _ (mem_univ _)
  have hemb : ∀ i, ⇑(((S i)ᶜ).orderEmbOfFin (hc i)) = w i := fun i => emb_eq (hc i) (w i) (hmem i) (hm i)
  have hSi : ∀ i j, S i = S j → i = j := fun i j e => by
    apply hi; rw [← hemb i, ← hemb j]; congr! 2
    rw [e]
  have hd : ∀ i j, perpVol (S j) k (w i) = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [if_pos rfl]
      have := perpVol_self (S i) (hc i)
      rwa [hemb] at this
    · rw [if_neg h]
      have := perpVol_ne (I := S i) (J := S j) (fun e => h (hSi i j e)) (hc i)
      rwa [hemb] at this
  have e : ∀ v, B v = ∑ j, B (w j) * perpVol (S j) k v := by
    intro v
    refine ext_sorted (B := fun v => ∑ j, B (w j) * perpVol (S j) k v) hB ?_ ?_ v
    · intro v σ
      show ∑ j, B (w j) * perpVol (S j) k (v ∘ σ) = sg σ * ∑ j, B (w j) * perpVol (S j) k v
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [pv_alt]; ring
    · intro v hv
      obtain ⟨i, rfl⟩ := ha v hv
      show B (w i) = ∑ j, B (w j) * perpVol (S j) k (w i)
      simp only [hd, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  have h1 : ip A B = ∑ j, B (w j) * ip A (perpVol (S j) k) := by
    unfold ip
    have : ∑ v, A v * B v = ∑ j, B (w j) * ∑ v, A v * perpVol (S j) k v := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [e v, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1]
  exact sum_congr rfl fun j _ => by rw [ip_pv (hc j) (w j) (hmem j) (hm j) hA, mul_comm]

/-- ordered pairs -/
def W2 : Fin 15 → Fin 2 → Fin 6 := ![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![0, 5], ![1, 2], ![1, 3], ![1, 4], ![1, 5],
  ![2, 3], ![2, 4], ![2, 5], ![3, 4], ![3, 5], ![4, 5]]
/-- ordered triples -/
def W3 : Fin 20 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 1, 5], ![0, 2, 3], ![0, 2, 4], ![0, 2, 5],
  ![0, 3, 4], ![0, 3, 5], ![0, 4, 5], ![1, 2, 3], ![1, 2, 4], ![1, 2, 5], ![1, 3, 4], ![1, 3, 5], ![1, 4, 5],
  ![2, 3, 4], ![2, 3, 5], ![2, 4, 5], ![3, 4, 5]]
/-- ordered quadruples -/
def W4 : Fin 15 → Fin 4 → Fin 6 := ![![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 2, 5], ![0, 1, 3, 4], ![0, 1, 3, 5],
  ![0, 1, 4, 5], ![0, 2, 3, 4], ![0, 2, 3, 5], ![0, 2, 4, 5], ![0, 3, 4, 5], ![1, 2, 3, 4], ![1, 2, 3, 5],
  ![1, 2, 4, 5], ![1, 3, 4, 5], ![2, 3, 4, 5]]

theorem all2 : ∀ a b : Fin 6, a < b → ∃ i, ![a, b] = W2 i := by decide +kernel
theorem all3 : ∀ a b c : Fin 6, a < b → b < c → ∃ i, ![a, b, c] = W3 i := by decide +kernel
theorem all4 : ∀ a b c d : Fin 6, a < b → b < c → c < d → ∃ i, ![a, b, c, d] = W4 i := by decide +kernel
theorem mono2 : ∀ i, StrictMono (W2 i) := by
  intro i; rw [Fin.strictMono_iff_lt_succ]; revert i; decide +kernel
theorem mono3 : ∀ i, StrictMono (W3 i) := by
  intro i; rw [Fin.strictMono_iff_lt_succ]; revert i; decide +kernel
theorem mono4 : ∀ i, StrictMono (W4 i) := by
  intro i; rw [Fin.strictMono_iff_lt_succ]; revert i; decide +kernel

theorem ip2s {A B : Ten 6 2} (hA : Alt A) (hB : Alt B) : ip A B = ∑ i, A (W2 i) * B (W2 i) := by
  refine ip_list W2 mono2 (by decide +kernel) (fun v hv => ?_) hA hB
  have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e]; exact all2 _ _ (hv (by decide))
theorem ip3s {A B : Ten 6 3} (hA : Alt A) (hB : Alt B) : ip A B = ∑ i, A (W3 i) * B (W3 i) := by
  refine ip_list W3 mono3 (by decide +kernel) (fun v hv => ?_) hA hB
  have e : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [e]; exact all3 _ _ _ (hv (by decide)) (hv (by decide))
theorem ip4s {A B : Ten 6 4} (hA : Alt A) (hB : Alt B) : ip A B = ∑ i, A (W4 i) * B (W4 i) := by
  refine ip_list W4 mono4 (by decide +kernel) (fun v hv => ?_) hA hB
  have e : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  rw [e]; exact all4 _ _ _ _ (hv (by decide)) (hv (by decide)) (hv (by decide))

end QGdSTo
#print axioms QGdSTo.ip4s
#print axioms QGdSTo.frm_four
