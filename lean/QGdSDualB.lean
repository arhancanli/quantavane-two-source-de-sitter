import QGdSDualA
import QGdSFour

/-! # One set of O5-planes, `d = 4`: the system in a frame, its flux equations in components -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

/-- The equations with one set of sources along `I` (`p = 5`), type IIB, after the O5 projection. -/
structure Sys5 (I : Finset (Fin 6)) (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3)
    (F : (q : ℕ) → Ten 6 q) (J : (q : ℕ) → Ten 6 q) (Λ t : ℝ) : Prop where
  E : Eqs f H F (fun x y => if x = y then (if x ∈ I then t else 0) else 0) J Λ t (2 * t)
  J2 : ∀ v, J 2 v = 0
  J4 : ∀ v, (∃ i, v i ∈ I) → J 4 v = 0
  J4n : nsq (J 4) = t ^ 2
  pf : ∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0
  pH : ∀ v, Odd (legs I v + 1) → H v = 0
  p1 : ∀ v, Odd (legs I v + 1) → F 1 v = 0
  p3 : ∀ v, Odd (legs I v + 0) → F 3 v = 0
  p5 : ∀ v, Odd (legs I v + 1) → F 5 v = 0
  Fe : ∀ q, Even q → F q = 0

section
variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ} {n m q : ℕ}

theorem Sys5.rotate {I I' : Finset (Fin 6)} (s : Sys5 I f H F J Λ t) {R : Fin 6 → Fin 6 → ℝ} (hR : Orth R)
    (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0) :
    Sys5 I' (rotf R f) (rot R H) (fun q => rot R (F q)) (fun q => rot R (J q)) Λ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rot_par hb s.pH, rot_par hb s.p1, rot_par hb s.p3, rot_par hb s.p5, ?_⟩
  · have := s.E.rotate hR
    convert this using 1
    funext x y; unfold conj
    have e : ∀ a b, R x a * R y b * (if a = b then (if a ∈ I then t else 0) else 0)
        = if a = b then R x a * R y a * (if a ∈ I then t else 0) else 0 := by
      intro a b
      by_cases h : a = b
      · rw [if_pos h, if_pos h, h]
      · rw [if_neg h, if_neg h, mul_zero]
    simp only [e, sum_ite_eq, mem_univ, if_true]
    have e2 : ∀ a, R x a * R y a * (if a ∈ I then t else 0) = (if x ∈ I' then t else 0) * (R x a * R y a) := by
      intro a
      rcases hb x a with h | h
      · by_cases ha : a ∈ I
        · rw [if_pos ha, if_pos (h.2 ha)]; ring
        · rw [if_neg ha, if_neg (fun hx => ha (h.1 hx))]; ring
      · rw [h]; ring
    rw [sum_congr rfl fun a _ => e2 a, ← mul_sum, hR.row]; split_ifs <;> simp
  · intro v; show rot R (J 2) v = 0; rw [show J 2 = 0 from funext s.J2, rot_zero]
  · rintro v ⟨i, hi⟩
    show rot R (J 4) v = 0
    unfold rot
    refine sum_eq_zero fun w _ => ?_
    rcases hb (v i) (w i) with h | h
    · rw [s.J4 w ⟨i, h.1 hi⟩, mul_zero]
    · rw [prod_eq_zero (mem_univ i) h, zero_mul]
  · show nsq (rot R (J 4)) = _; rw [nsq_rot hR, s.J4n]
  · intro a b c h
    exact rot_par (A := ften f) (s := 0) hb (fun v hv => s.pf _ _ _ (by
      have : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
      rw [this]; exact hv)) ![a, b, c] h
  · intro q hq; funext v; show rot R (F q) v = 0; rw [s.Fe q hq, rot_zero]

/-- The form `G` with the first two legs fixed. -/
def i2 (G : Ten n (m + 2)) (i j : Fin n) : Ten n m := fun u => G (Fin.cons i (Fin.cons j u))

theorem alt_i2 {G : Ten n (m + 2)} (hG : Alt G) (i j) : Alt (i2 G i j) :=
  Alt.contract (A := fun u => G (Fin.cons i u)) (hG.contract i) j

theorem i2_swap {G : Ten n (m + 2)} (hG : Alt G) (i j) : i2 G i j = fun u => (-1) * i2 G j i u := by
  funext u
  show G (Fin.cons i (Fin.cons j u)) = (-1) * G (Fin.cons j (Fin.cons i u))
  have : (Fin.cons i (Fin.cons j u) : Fin (m + 2) → Fin n)
      = Fin.cons j (Fin.cons i u) ∘ Equiv.swap 0 1 := by
    funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
    · simp
    · show _ = (Fin.cons j (Fin.cons i u) : Fin (m + 2) → Fin n) (Equiv.swap 0 1 1)
      rw [Equiv.swap_apply_right]; rfl
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (show k.succ.succ ≠ (0 : Fin (m + 2)) from Fin.succ_ne_zero _)
        (show k.succ.succ ≠ (1 : Fin (m + 2)) from fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
      rfl
  rw [this, hG.swap _ (by simp)]; ring

theorem ip_smul_l (r : ℝ) (A B : Ten n q) : ip (fun v => r * A v) B = r * ip A B := by
  unfold ip; rw [mul_left_comm, mul_sum univ _ r]; congr 1; exact sum_congr rfl fun v _ => by ring
theorem ip_smul_r (r : ℝ) (A B : Ten n q) : ip A (fun v => r * B v) = r * ip A B := by
  unfold ip; rw [mul_left_comm, mul_sum univ _ r]; congr 1; exact sum_congr rfl fun v _ => by ring
theorem ip_comm (A B : Ten n q) : ip A B = ip B A := by
  unfold ip; congr 1; exact sum_congr rfl fun v _ => by ring

theorem ip1 (A B : Ten n 1) : ip A B = ∑ a, A ![a] * B ![a] := by
  unfold ip; rw [sum_cons]; simp; rfl
theorem ip2 (A B : Ten n 2) : ip A B = 1 / 2 * ∑ a, ∑ b, A ![a, b] * B ![a, b] := by
  unfold ip; simp only [sum_cons (q := 1), sum_cons (q := 0)]; simp; rfl
theorem cip2' (A B : Ten n 2) (x y) : cip A B x y = ∑ a, A ![x, a] * B ![y, a] := by
  unfold cip; simp only [sum_cons (q := 0)]; simp; rfl

theorem cip_z {A : Ten n (m + 1)} (B : Ten n (m + 1)) {x : Fin n} (y) (h : ∀ u, A (Fin.cons x u) = 0) :
    cip A B x y = 0 := by unfold cip; simp [h]
theorem cip_z' (A : Ten n (m + 1)) {B : Ten n (m + 1)} {y : Fin n} (x) (h : ∀ u, B (Fin.cons y u) = 0) :
    cip A B x y = 0 := by unfold cip; simp [h]
theorem cip_symm (A : Ten n (m + 1)) (x y) : cip A A x y = cip A A y x := by
  unfold cip; congr 1; exact sum_congr rfl fun v _ => by ring
theorem ric_symm (f : Fin n → Fin n → Fin n → ℝ) (x y) : ric f x y = ric f y x := by
  unfold ric
  rw [sum_comm (f := fun a c => f a x c * f c y a)]
  congr 1; congr 1; congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  · congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  · congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem lin3 (C X Y Z : Ten n q) (a b c : ℝ) : ∑ w, C w * (a * X w + b * Y w + c * Z w)
    = a * ∑ w, C w * X w + b * ∑ w, C w * Y w + c * ∑ w, C w * Z w := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by ring

namespace Sys5
variable {I : Finset (Fin 6)} (s : Sys5 I f H F J Λ t)
include s

theorem nsum : ∑ q ∈ range 7, nsq (F q) = nsq (F 1) + nsq (F 3) + nsq (F 5) := by
  simp only [sum_range_succ, sum_range_zero, s.Fe 0 (by decide), s.Fe 2 (by decide), s.Fe 4 (by decide),
    s.Fe 6 (by decide), nsq_zero]
  ring

/-- Equations (p5tr). -/
theorem traces : t = 8 * Λ + nsq H + nsq (F 3) + 2 * nsq (F 5) ∧
    nsq (F 1) = 4 * Λ + nsq H + nsq (F 5) := by
  have h1 := s.E.L1; have h2 := s.E.L2
  rw [s.nsum] at h1
  simp only [sum_range_succ, sum_range_zero, s.Fe 0 (by decide), s.Fe 2 (by decide), s.Fe 4 (by decide),
    s.Fe 6 (by decide), nsq_zero] at h2
  push_cast at h2
  exact ⟨by linarith, by linarith⟩

theorem ein (x y) : ric f x y = 1 / 2 * cip H H x y + 1 / 2 * (cip (F 1) (F 1) x y
    + cip (F 3) (F 3) x y + cip (F 5) (F 5) x y) + if x = y then (if x ∈ I then 1 / 2 * t else 0)
      - 1 / 4 * (t + (nsq (F 1) + nsq (F 3) + nsq (F 5))) else 0 := by
  rw [s.E.ein x y, s.nsum]
  have e : ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x y
      = cip (F 1) (F 1) x y + cip (F 3) (F 3) x y + cip (F 5) (F 5) x y := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero]
    have a2 : cip (F (1 + 1)) (F (1 + 1)) x y = 0 := cip_z _ _ fun u => by
      rw [show F (1 + 1) = 0 from s.Fe 2 (by decide)]; rfl
    have a4 : cip (F (3 + 1)) (F (3 + 1)) x y = 0 := cip_z _ _ fun u => by
      rw [show F (3 + 1) = 0 from s.Fe 4 (by decide)]; rfl
    have a6 : cip (F (5 + 1)) (F (5 + 1)) x y = 0 := cip_z _ _ fun u => by
      rw [show F (5 + 1) = 0 from s.Fe 6 (by decide)]; rfl
    rw [a2, a4, a6]
    show 0 + cip (F 1) (F 1) x y + 0 + cip (F 3) (F 3) x y + 0 + cip (F 5) (F 5) x y + 0 = _
    ring
  rw [e]
  by_cases h : x = y
  · simp only [if_pos h]; split_ifs <;> ring
  · simp only [if_neg h]; ring

/-- The `H` equation in components. -/
theorem KB (i j) : -(1 / 2) * ∑ a, ∑ b, f i a b * H ![a, b, j] + 1 / 2 * ∑ b, F 1 ![b] * F 3 ![i, j, b]
      + 1 / 2 * ip (F 3) (i2 (F 5) i j)
    - (-(1 / 2) * ∑ a, ∑ b, f j a b * H ![a, b, i] + 1 / 2 * ∑ b, F 1 ![b] * F 3 ![j, i, b]
      + 1 / 2 * ip (F 3) (i2 (F 5) j i)) = 0 := by
  have h := asym_zero (fun w : Fin 2 → Fin 6 => -(1 / 2) * (∑ a, ∑ b, f (w 0) a b * H ![a, b, w 1])
    + 1 / 2 * (∑ b, F 1 ![b] * F 3 ![w 0, w 1, b]) + 1 / 2 * ip (F 3) (i2 (F 5) (w 0) (w 1)))
    (fun C hC => ?_) ![i, j]
  · rw [asym_two] at h; exact h
  have e := s.E.fluxB C hC
  simp only [sum_range_succ, sum_range_zero, s.Fe 0 (by decide), s.Fe 2 (by decide), s.Fe 4 (by decide),
    wedge_zero, ip_zero_left] at e
  have a1 : ip (dext f C) H = _ := adj1 C s.E.altH
  have a2 : ip (wedge C (F 1)) (F (2 + 1)) = _ := ip_wedge_l C (F 1) (G := F 3) (s.E.altF 3)
  have a3 : ip (wedge C (F 3)) (F (2 + 3)) = _ := ip_wedge_l C (F 3) (G := F 5) (s.E.altF 5)
  have b2 : ∀ u : Fin 2 → Fin 6, ip (F 1) (fun w => F 3 (Fin.append u w : Fin (2 + 1) → Fin 6))
      = ∑ b, F 1 ![b] * F 3 ![u 0, u 1, b] := by
    intro u; rw [ip1]
    refine sum_congr rfl fun b _ => congrArg₂ (· * ·) rfl (congrArg (F 3) (funext fun k => ?_))
    fin_cases k <;> rfl
  have b3 : ∀ u : Fin 2 → Fin 6, ip (F 3) (fun w => F 5 (Fin.append u w : Fin (2 + 3) → Fin 6))
      = ip (F 3) (i2 (F 5) (u 0) (u 1)) := by
    intro u; congr 1; funext w; refine congrArg (F 5) (funext fun k => ?_)
    fin_cases k <;> rfl
  simp only [b2] at a2; simp only [b3] at a3
  rw [a1, a2, a3] at e
  rw [lin3]
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [f2] at e; linarith

/-- The `F₃` equation in components. -/
theorem K1 (i j) : -(1 / 2) * ∑ a, ∑ b, f i a b * F 3 ![a, b, j] - 1 / 2 * ip H (i2 (F 5) i j)
    - (-(1 / 2) * ∑ a, ∑ b, f j a b * F 3 ![a, b, i] - 1 / 2 * ip H (i2 (F 5) j i)) = 0 := by
  have h := asym_zero (fun w : Fin 2 → Fin 6 => -(1 / 2) * (∑ a, ∑ b, f (w 0) a b * F 3 ![a, b, w 1])
    + -(1 / 2) * ip H (i2 (F 5) (w 0) (w 1)) + 0 * 0) (fun C hC => ?_) ![i, j]
  · rw [asym_two] at h
    have h' : -(1 / 2) * (∑ a, ∑ b, f i a b * F 3 ![a, b, j]) + -(1 / 2) * ip H (i2 (F 5) i j) + 0 * 0
        - (-(1 / 2) * (∑ a, ∑ b, f j a b * F 3 ![a, b, i]) + -(1 / 2) * ip H (i2 (F 5) j i) + 0 * 0) = 0 := h
    linarith
  have e := s.E.fluxC 1 C hC
  have a1 : ip (dext f C) (F (2 + 1)) = _ := adj1 C (s.E.altF 3)
  have a2 : ip (wedge H C) (F (3 + (1 + 1))) = _ := ip_wedge_r H C (G := F 5) (s.E.altF 5)
  have b2 : ∀ w : Fin 2 → Fin 6, ip H (fun u => F 5 (Fin.append u w : Fin (3 + 2) → Fin 6))
      = ip H (i2 (F 5) (w 0) (w 1)) := by
    intro w; congr 1; funext u
    have : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
    rw [this]; exact app32 (s.E.altF 5) u _ _
  simp only [b2] at a2
  rw [a1, a2] at e
  rw [lin3 C (fun w => ∑ a, ∑ b, f (w 0) a b * F 3 ![a, b, w 1]) (fun w => ip H (i2 (F 5) (w 0) (w 1)))
    (fun _ => 0)]
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [f2] at e; linarith

/-- The `F₅` equation in components. -/
theorem K3 (i j k l) : ∑ a, ∑ b, f i a b * F 5 ![a, b, j, k, l] - ∑ a, ∑ b, f j a b * F 5 ![a, b, i, k, l]
    - ∑ a, ∑ b, f k a b * F 5 ![a, b, j, i, l] - ∑ a, ∑ b, f l a b * F 5 ![a, b, j, k, i] = 0 := by
  have h := asym_zero (fun w : Fin 4 → Fin 6 => ∑ a, ∑ b, f (w 0) a b * F 5 ![a, b, w 1, w 2, w 3])
    (fun C hC => ?_) ![i, j, k, l]
  · rw [asymA13] at h
    · have h' : 6 * (∑ a, ∑ b, f i a b * F 5 ![a, b, j, k, l] - ∑ a, ∑ b, f j a b * F 5 ![a, b, i, k, l]
        - ∑ a, ∑ b, f k a b * F 5 ![a, b, j, i, l] - ∑ a, ∑ b, f l a b * F 5 ![a, b, j, k, i]) = 0 := h
      linarith
    · intro x v σ
      have k : ∀ (a b : Fin 6) (w : Fin 3 → Fin 6), F 5 ![a, b, w 0, w 1, w 2] = i2 (F 5) a b w := by
        intro a b w; refine congrArg (F 5) (funext fun k => ?_); fin_cases k <;> rfl
      show ∑ a, ∑ b, f x a b * F 5 ![a, b, (v ∘ σ) 0, (v ∘ σ) 1, (v ∘ σ) 2]
        = sg σ * ∑ a, ∑ b, f x a b * F 5 ![a, b, v 0, v 1, v 2]
      simp only [k, mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [alt_i2 (s.E.altF 5) a b v σ]; ring
  have e := s.E.fluxC 3 C hC
  have a1 : ip (dext f C) (F (2 + 3)) = _ := adj3 C (s.E.altF 5)
  have a2 : F (3 + (3 + 1)) = 0 := (s.E.altF 7).eq_zero_of_lt (by norm_num)
  rw [a1, a2, ip_zero_right] at e
  linarith

theorem d1 (a b) : ∑ u, f u a b * F 1 ![u] = 0 := by
  have h := s.E.bi1 ![a, b]
  rw [s.J2, dext_one s.E.anti] at h; linarith

theorem b3 (a b c e) : -∑ u, (f u a b * F 3 ![u, c, e] - f u a c * F 3 ![u, b, e] + f u a e * F 3 ![u, b, c]
      + f u b c * F 3 ![u, a, e] - f u b e * F 3 ![u, a, c] + f u c e * F 3 ![u, a, b])
    - (H ![a, b, c] * F 1 ![e] - H ![a, b, e] * F 1 ![c] + H ![a, c, e] * F 1 ![b]
      - H ![b, c, e] * F 1 ![a]) = J 4 ![a, b, c, e] := by
  have h := s.E.bi3 ![a, b, c, e]
  rw [dext_three s.E.anti (s.E.altF 3), wedgeA31 s.E.altH] at h; exact h

end Sys5
end
end QGdS
#print axioms QGdS.Sys5.rotate
#print axioms QGdS.Sys5.KB
#print axioms QGdS.Sys5.K1
#print axioms QGdS.Sys5.K3
#print axioms QGdS.Sys5.b3
