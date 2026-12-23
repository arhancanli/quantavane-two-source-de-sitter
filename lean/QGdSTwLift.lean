import QGdSTwChk
import QGdSExNewton

/-! # From a zero found by the Newton argument to a configuration -/

namespace QGdSTw
open Finset QGdS QGdSTo QGdSEx
set_option maxHeartbeats 1000000

variable {n : ℕ}

/-- a quadratic form in the Newton unknowns, as a polynomial in `y 1, …, y n` -/
def liftQ (L : Quad n) : Mon := L.map fun m => (m.1, m.2.1.val + 1, m.2.2.val + 1)

/-- the `n` equations with constants `c`, and the definitions of the two charges -/
def rawL (L : Fin n → Quad n) (c : Fin n → ℤ) (T1 T2 : Quad n) : List Mon :=
  (List.ofFn fun j => (c j, 0, 0) :: liftQ (L j)) ++ [(-1, 0, n + 1) :: liftQ T1, (-1, 0, n + 2) :: liftQ T2]

/-- integer combination of polynomials -/
def lc : List ℤ → List Mon → Mon
  | c :: cs, r :: rs => if c = 0 then lc cs rs else sc c r ++ lc cs rs
  | _, _ => []

/-- each polynomial of the basis, times a non-zero number, is the given combination of `R` -/
def chkS (R : List Mon) : List (ℤ × List ℤ) → List ((ℕ × ℕ) × Mon) → Bool
  | s :: S, e :: E => (s.1 != 0) && ((nf (sc (-s.1) e.2 ++ lc s.2 R)).all fun m => m.1 == 0) && chkS R S E
  | [], e :: E => false
  | _, [] => true

theorem ev_lc {y : ℕ → ℝ} : ∀ (cs : List ℤ) (R : List Mon), (∀ r ∈ R, ev y r = 0) → ev y (lc cs R) = 0
  | [], _, _ => by simp [lc]
  | _ :: _, [], _ => by simp [lc]
  | c :: cs, r :: rs, h => by
    unfold lc
    have h' := ev_lc cs rs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    split_ifs
    · exact h'
    · rw [ev_app, ev_sc, h r List.mem_cons_self, h']; ring

theorem chkS_sound {y : ℕ → ℝ} {R : List Mon} (hR : ∀ r ∈ R, ev y r = 0) : ∀ (S : List (ℤ × List ℤ))
    (E : List ((ℕ × ℕ) × Mon)), chkS R S E = true → ∀ e ∈ E, ev y e.2 = 0
  | _, [], _ => fun e he => by simp at he
  | [], e :: E, h => by simp [chkS] at h
  | s :: S, e :: E, h => by
    unfold chkS at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 : ev y (nf (sc (-s.1) e.2 ++ lc s.2 R)) = 0 := by
      unfold ev
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      have := List.all_eq_true.1 h2 m hm
      have : m.1 = 0 := by simpa using this
      rw [this]; simp
    rw [ev_nf, ev_app, ev_sc, ev_lc _ _ hR, add_zero] at h4
    have h5 : s.1 ≠ 0 := by simpa using h1
    have h6 : ev y e.2 = 0 := (mul_eq_zero.1 h4).resolve_left (by push_cast; exact neg_ne_zero.2 (by exact_mod_cast h5))
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h6
    · exact chkS_sound hR S E h3 e' he'

/-- the point: `y 0 = 1`, the Newton unknowns divided by the scale, the two charges -/
noncomputable def pt (Y : Fin n → ℝ) (X t1 t2 : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if h : k - 1 < n then Y ⟨k - 1, h⟩ / X else if k = n + 1 then t1 else t2

theorem pt_succ (Y : Fin n → ℝ) (X t1 t2 : ℝ) (i : Fin n) : pt Y X t1 t2 (i.val + 1) = Y i / X := by
  unfold pt
  rw [if_neg (by omega), dif_pos (by simp)]
  rfl

theorem ev_lift (Y : Fin n → ℝ) (X t1 t2 : ℝ) : ∀ L : Quad n, ev (pt Y X t1 t2) (liftQ L) = qf L Y / X ^ 2
  | [] => by simp [liftQ, qf]
  | m :: L => by
    have e : liftQ (m :: L) = (m.1, m.2.1.val + 1, m.2.2.val + 1) :: liftQ L := rfl
    have e' : qf (m :: L) Y = (m.1 : ℝ) * Y m.2.1 * Y m.2.2 + qf L Y := by simp [qf]
    rw [e, ev_cons, ev_lift Y X t1 t2 L, e']
    simp only [pt_succ]
    ring

/-- **From a zero to a solution.** -/
theorem Data.OK.exists_config {P : Data} {D : ℤ} {E : List ((ℕ × ℕ) × Mon)} (K : P.OK D E)
    (hn : P.t1 = (1, n + 1) ∧ P.t2 = (1, n + 2)) (Y : Fin n → ℝ) (X : ℤ) (hX : X ≠ 0) (c C : Fin n → ℤ)
    (hC : ∀ j, C j = c j * X ^ 2) {L : Fin n → Quad n} (h : ∀ j, (C j : ℝ) + qf (L j) Y = 0) {T1 T2 : Quad n}
    {S : List (ℤ × List ℤ)} (hS : chkS (rawL L c T1 T2) S E = true) (h6 : qf T2 Y < 0) :
    ∃ D : Config 6, D.IsSolution ∧ D.Λ = 1 ∧ 0 < D.t P.I1 ∧ D.t P.I2 < 0 ∧
      (∀ I, I ≠ P.I1 → I ≠ P.I2 → D.t I = 0) ∧ (∀ I, D.O I ↔ I = P.I1) := by
  have hX' : (X : ℝ) ≠ 0 := by exact_mod_cast hX
  have hX2 : 0 < (X : ℝ) ^ 2 := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = pt Y (X : ℝ) (qf T1 Y / (X : ℝ) ^ 2) (qf T2 Y / (X : ℝ) ^ 2) := ⟨_, rfl⟩
  have h0 : y 0 = 1 := by rw [hy]; rfl
  have y1 : y (n + 1) = qf T1 Y / (X : ℝ) ^ 2 := by
    rw [hy]; unfold pt; rw [if_neg (by omega), dif_neg (by omega), if_pos rfl]
  have y2 : y (n + 2) = qf T2 Y / (X : ℝ) ^ 2 := by
    rw [hy]; unfold pt; rw [if_neg (by omega), dif_neg (by omega), if_neg (by omega)]
  have hL : ∀ L : Quad n, ev y (liftQ L) = qf L Y / (X : ℝ) ^ 2 := fun L => by rw [hy, ev_lift]
  have hR : ∀ r ∈ rawL L c T1 T2, ev y r = 0 := by
    intro r hr
    unfold rawL at hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
      rw [ev_cons, hL]
      show (c j : ℝ) * y 0 * y 0 + _ = 0
      have := h j; rw [hC j] at this; push_cast at this
      rw [h0]; field_simp; linarith
    · rcases List.mem_cons.1 hr with rfl | hr
      · rw [ev_cons, hL]; show ((-1 : ℤ) : ℝ) * y 0 * y (n + 1) + _ = 0
        rw [h0, y1]; push_cast; ring
      · rw [List.mem_singleton.1 hr, ev_cons, hL]; show ((-1 : ℤ) : ℝ) * y 0 * y (n + 2) + _ = 0
        rw [h0, y2]; push_cast; ring
  have hE := chkS_sound hR S E hS
  have v1 : val y P.t1 = y (n + 1) := by rw [hn.1]; simp [val]
  have v2 : val y P.t2 = y (n + 2) := by rw [hn.2]; simp [val]
  have t2 : val y P.t2 < 0 := by rw [v2, y2]; exact div_neg_of_neg_of_pos h6 hX2
  have sol := Data.isSolution K h0 hE t2.le
  have e1 : (P.cfg y).t P.I1 = val y P.t1 := by
    show (if P.I1 = P.I1 then val y P.t1 else 0) + (if P.I1 = P.I2 then val y P.t2 else 0) = _
    rw [if_pos rfl, if_neg K.ne, add_zero]
  have e2 : (P.cfg y).t P.I2 = val y P.t2 := by
    show (if P.I2 = P.I1 then val y P.t1 else 0) + (if P.I2 = P.I2 then val y P.t2 else 0) = _
    rw [if_pos rfl, if_neg K.ne.symm, zero_add]
  refine ⟨P.cfg y, sol, rfl, ?_, by rw [e2]; exact t2, ?_, fun I => Iff.rfl⟩
  · have l := sol.L1
    rw [Data.sumT K h0 hE] at l
    have l' : 4 * (1 : ℝ) = val y P.t1 + val y P.t2 - (P.cfg y).F2 := l
    have hF : 0 ≤ (P.cfg y).F2 := sum_nonneg fun q _ => nsq_nonneg _
    rw [e1]; linarith
  · intro I h1 h2
    show (if I = P.I1 then val y P.t1 else 0) + (if I = P.I2 then val y P.t2 else 0) = 0
    rw [if_neg h1, if_neg h2, add_zero]

end QGdSTw
#print axioms QGdSTw.Data.OK.exists_config
