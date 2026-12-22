import QGdSRot

/-! # Component formulas for `d` and for the flux equations -/

namespace QGdS
open Finset

variable {n p q m : ℕ}

theorem sg_mul (σ τ : Equiv.Perm (Fin q)) : sg (σ * τ) = sg σ * sg τ := by
  unfold sg; rw [map_mul]; push_cast; ring

theorem alt_asym (T : Ten n q) : Alt (asym T) := by
  intro v τ
  unfold asym; rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rw [Equiv.coe_mulLeft, sg_mul, ← mul_assoc, ← mul_assoc, sg_mul_self, one_mul]; rfl

theorem sum_asym_mul (T : Ten n q) {G : Ten n q} (hG : Alt G) :
    ∑ v, asym T v * G v = q.factorial * ∑ v, T v * G v := by
  unfold asym; simp_rw [sum_mul]; rw [sum_comm]
  have : ∀ σ : Equiv.Perm (Fin q), ∑ v, sg σ * T (v ∘ σ) * G v = ∑ v, T v * G v := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun v => ?_
    have : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) v = v ∘ σ := by ext; simp
    rw [this, hG]; ring
  simp_rw [this]; simp [Finset.card_univ, Fintype.card_perm]

/-! Counting the components that contain a given direction. -/

theorem count_dir {A : Ten n (m + 1)} (hA : Alt A) (x : Fin n) :
    ∑ v, ∑ i, (if v i = x then A v ^ 2 else 0) = (m + 1) * ∑ u, A (Fin.cons x u) ^ 2 := by
  rw [sum_comm]
  have h0 : ∑ v : Fin (m + 1) → Fin n, (if v 0 = x then A v ^ 2 else 0)
      = ∑ u, A (Fin.cons x u) ^ 2 := by
    rw [sum_cons]; simp only [Fin.cons_zero]
    rw [sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]; simp
  have : ∀ i : Fin (m + 1), ∑ v : Fin (m + 1) → Fin n, (if v i = x then A v ^ 2 else 0)
      = ∑ u, A (Fin.cons x u) ^ 2 := by
    intro i
    rw [← h0]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl _)) _ _ fun v => ?_
    have : (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl (Fin n))) v = v ∘ Equiv.swap 0 i := by
      ext; simp
    rw [this, hA, mul_pow, sq (sg _), sg_mul_self, one_mul]; simp
  simp_rw [this]; simp

theorem count_le {A : Ten n (m + 1)} (hA : Alt A) (x : Fin n) (v) :
    ∑ i, (if v i = x then A v ^ 2 else 0) ≤ A v ^ 2 := by
  by_cases h : ∃ i, v i = x
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i, if_pos hi]
    · intro j _ hj
      split_ifs with h
      · rw [hA.eq_zero hj (h.trans hi.symm)]; simp
      · rfl
    · simp
  · push Not at h
    rw [sum_eq_zero fun i _ => if_neg (h i)]; exact sq_nonneg _

/-- `|ι_x A|² ≤ |A|²`. -/
theorem cip_le {A : Ten n (m + 1)} (hA : Alt A) (x : Fin n) : cip A A x x ≤ nsq A := by
  have h := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin (m + 1) → Fin n))) => count_le hA x v
  rw [count_dir hA] at h
  unfold cip nsq ip
  simp only [← sq]
  rw [Nat.factorial_succ]; push_cast
  have hm : (0 : ℝ) < m.factorial := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hm (by positivity)]
  nlinarith

/-- `|A|² = |ι_x A|²` if every component contains the direction `x`. -/
theorem nsq_eq_cip {A : Ten n (m + 1)} (hA : Alt A) (x : Fin n)
    (h : ∀ v, (∀ i, v i ≠ x) → A v = 0) : nsq A = cip A A x x := by
  have e : ∀ v, ∑ i, (if v i = x then A v ^ 2 else 0) = A v ^ 2 := by
    intro v
    by_cases h' : ∃ i, v i = x
    · obtain ⟨i, hi⟩ := h'
      rw [sum_eq_single i, if_pos hi]
      · intro j _ hj
        split_ifs with h
        · rw [hA.eq_zero hj (h.trans hi.symm)]; simp
        · rfl
      · simp
    · push Not at h'
      rw [h v h']; simp
  have h := count_dir hA x
  simp_rw [e] at h
  unfold cip nsq ip
  simp only [← sq]
  rw [h, Nat.factorial_succ]; push_cast; field_simp

/-! Low-degree antisymmetrisation. -/

theorem asym_succ (T : Ten n (q + 1)) (v) : asym T v = ∑ p : Fin (q + 1),
    (if p = 0 then 1 else -1) * asym (fun w => T (Fin.cons (v p) w))
      (fun x => v (Equiv.swap 0 p x.succ)) := by
  unfold asym
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun σ _ => ?_
  have hs : sg (Equiv.Perm.decomposeFin.symm (p, σ)) = (if p = 0 then 1 else -1) * sg σ := by
    unfold sg; rw [Equiv.Perm.decomposeFin.symm_sign]; split_ifs <;> simp
  have hv : v ∘ Equiv.Perm.decomposeFin.symm (p, σ)
      = Fin.cons (v p) ((fun x => v (Equiv.swap 0 p x.succ)) ∘ σ) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hs, hv]; ring

theorem asym_one (T : Ten n 1) (v) : asym T v = T ![v 0] := by
  have : ![v 0] = v := by funext i; fin_cases i; rfl
  rw [this]; simp [asym, sg]

theorem asym_two (T : Ten n 2) (v) : asym T v = T ![v 0, v 1] - T ![v 1, v 0] := by
  rw [asym_succ, Fin.sum_univ_two, asym_one, asym_one]
  change (if (0 : Fin 2) = 0 then (1 : ℝ) else -1) * T ![v 0, v 1]
    + (if (1 : Fin 2) = 0 then (1 : ℝ) else -1) * T ![v 1, v 0] = _
  simp; ring

theorem asym_three (T : Ten n 3) (v) : asym T v = T ![v 0, v 1, v 2] - T ![v 0, v 2, v 1]
    - T ![v 1, v 0, v 2] + T ![v 1, v 2, v 0] - T ![v 2, v 1, v 0] + T ![v 2, v 0, v 1] := by
  rw [asym_succ, Fin.sum_univ_three, asym_two, asym_two, asym_two]
  change (if (0 : Fin 3) = 0 then (1 : ℝ) else -1) * (T ![v 0, v 1, v 2] - T ![v 0, v 2, v 1])
    + (if (1 : Fin 3) = 0 then (1 : ℝ) else -1) * (T ![v 1, v 0, v 2] - T ![v 1, v 2, v 0])
    + (if (2 : Fin 3) = 0 then (1 : ℝ) else -1) * (T ![v 2, v 1, v 0] - T ![v 2, v 0, v 1]) = _
  simp; ring

theorem asym_four (T : Ten n 4) (h1 : ∀ a b c e, T ![a, b, c, e] = -T ![b, a, c, e])
    (h2 : ∀ a b c e, T ![a, b, c, e] = -T ![a, b, e, c]) (a b c e) :
    asym T ![a, b, c, e] = 4 * (T ![a, b, c, e] - T ![a, c, b, e] + T ![a, e, b, c]
      + T ![b, c, a, e] - T ![b, e, a, c] + T ![c, e, a, b]) := by
  rw [asym_succ, Fin.sum_univ_four, asym_three, asym_three, asym_three, asym_three]
  change (if (0 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![a, b, c, e] - T ![a, b, e, c]
      - T ![a, c, b, e] + T ![a, c, e, b] - T ![a, e, c, b] + T ![a, e, b, c])
    + (if (1 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![b, a, c, e] - T ![b, a, e, c]
      - T ![b, c, a, e] + T ![b, c, e, a] - T ![b, e, c, a] + T ![b, e, a, c])
    + (if (2 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![c, b, a, e] - T ![c, b, e, a]
      - T ![c, a, b, e] + T ![c, a, e, b] - T ![c, e, a, b] + T ![c, e, b, a])
    + (if (3 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![e, b, c, a] - T ![e, b, a, c]
      - T ![e, c, b, a] + T ![e, c, a, b] - T ![e, a, c, b] + T ![e, a, b, c]) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  linarith [h2 a b e c, h2 a c e b, h2 a e c b, h1 b a c e, h1 b a e c, h2 b c e a, h2 b e c a,
    h1 c b a e, h1 c b e a, h1 c a b e, h1 c a e b, h2 c e b a, h1 e b c a, h1 e b a c, h1 e c b a,
    h1 e c a b, h1 e a c b, h1 e a b c]

/-! `d` of forms of degree 1, 2, 3. -/

variable {f : Fin n → Fin n → Fin n → ℝ}

theorem dext_one (hf : ∀ a b c, f a b c = -f a c b) (A : Ten n 1) (a b) :
    dext f A ![a, b] = -∑ u, f u a b * A ![u] := by
  rw [dext_eq, asym_two (con (p := 2) (q := 0) (ften f) A)]
  have e : ∀ a b, con (p := 2) (q := 0) (ften f) A ![a, b] = ∑ u, f u a b * A ![u] := by
    intro a b; unfold con
    refine sum_congr rfl fun u _ => ?_
    congr 1; congr 1; funext i; fin_cases i; rfl
  change -(1 / (2 * ((Nat.factorial 0 : ℕ) : ℝ))) * (con (p := 2) (q := 0) (ften f) A ![a, b]
    - con (p := 2) (q := 0) (ften f) A ![b, a]) = _
  have q : ∑ u, f u b a * A ![u] = -∑ u, f u a b * A ![u] := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [hf u b a]; ring
  rw [e, e, q, Nat.factorial_zero]; push_cast; ring

theorem con_two (A : Ten n 2) (a b c) :
    con (p := 2) (q := 1) (ften f) A ![a, b, c] = ∑ u, f u a b * A ![u, c] := by
  unfold con
  refine sum_congr rfl fun u _ => ?_
  congr 1; congr 1; funext i; fin_cases i <;> rfl

theorem dext_two (hf : ∀ a b c, f a b c = -f a c b) (A : Ten n 2) (a b c) :
    dext f A ![a, b, c] = -∑ u, (f u a b * A ![u, c] + f u b c * A ![u, a] + f u c a * A ![u, b]) := by
  rw [dext_eq, asym_three (con (p := 2) (q := 1) (ften f) A)]
  change -(1 / (2 * ((Nat.factorial 1 : ℕ) : ℝ))) * (con (p := 2) (q := 1) (ften f) A ![a, b, c]
    - con (p := 2) (q := 1) (ften f) A ![a, c, b] - con (p := 2) (q := 1) (ften f) A ![b, a, c]
    + con (p := 2) (q := 1) (ften f) A ![b, c, a] - con (p := 2) (q := 1) (ften f) A ![c, b, a]
    + con (p := 2) (q := 1) (ften f) A ![c, a, b]) = _
  simp only [con_two]
  have q : ∀ a b c, ∑ u, f u a b * A ![u, c] = -∑ u, f u b a * A ![u, c] := by
    intro a b c
    rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [hf u a b]; ring
  rw [q a c b, q b a c, q c b a, sum_add_distrib, sum_add_distrib, Nat.factorial_one]
  push_cast; ring

theorem con_three (A : Ten n 3) (a b c e) :
    con (p := 2) (q := 2) (ften f) A ![a, b, c, e] = ∑ u, f u a b * A ![u, c, e] := by
  unfold con
  refine sum_congr rfl fun u _ => ?_
  congr 1; congr 1; funext i; fin_cases i <;> rfl

theorem dext_three (hf : ∀ a b c, f a b c = -f a c b) {A : Ten n 3} (hA : Alt A) (a b c e) :
    dext f A ![a, b, c, e] = -∑ u, (f u a b * A ![u, c, e] - f u a c * A ![u, b, e]
      + f u a e * A ![u, b, c] + f u b c * A ![u, a, e] - f u b e * A ![u, a, c]
      + f u c e * A ![u, a, b]) := by
  rw [dext_eq, asym_four (con (p := 2) (q := 2) (ften f) A)]
  · simp only [con_three, sum_add_distrib, sum_sub_distrib, Nat.factorial]; push_cast; ring
  · intro a b c e
    rw [con_three, con_three, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by rw [hf u a b]; ring
  · intro a b c e
    rw [con_three, con_three, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by rw [(hA.three u c e).2]; ring

theorem comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (g : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, g a b c = ∑ c, ∑ a, ∑ b, g a b c :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

/-- The equation of motion of a four-form in components. -/
theorem flux_four (G : Ten n 4) (hG : Alt G)
    (h : ∀ C : Ten n 3, Alt C → ip (dext f C) (G : Ten n (2 + 2)) = 0) (v : Fin 3 → Fin n) :
    asym (fun w => ∑ b, ∑ c, f (w 0) b c * G ![b, c, w 1, w 2]) v = 0 := by
  set K : Ten n 3 := fun w => ∑ b, ∑ c, f (w 0) b c * G ![b, c, w 1, w 2] with hK
  have h1 := h (asym K) (alt_asym K)
  have h2 : ∑ w : Fin 4 → Fin n, con (p := 2) (q := 2) (ften f) (asym K) w * G w
      = ∑ w, asym K w * K w := by
    simp only [sum_cons (q := 3), sum_cons (q := 2), sum_cons (q := 1), sum_cons (q := 0)]
    have e0 : ∀ v : Fin 0 → Fin n, v = ![] := fun v => Subsingleton.elim _ _
    have e4 : ∀ a b c e : Fin n, (Fin.cons a ![b, c, e] : Fin 4 → Fin n) = ![a, b, c, e] :=
      fun _ _ _ _ => rfl
    have e3 : ∀ a b c : Fin n, (Fin.cons a (Fin.cons b (Fin.cons c (![] : Fin 0 → Fin n))) :
      Fin 3 → Fin n) = ![a, b, c] := fun _ _ _ => rfl
    simp only [e0, Finset.univ_unique, sum_singleton, e4, e3, con_three]
    have : ∀ u a b, K ![u, a, b] = ∑ x, ∑ y, f u x y * G ![x, y, a, b] := fun _ _ _ => rfl
    simp only [this, sum_mul, mul_sum]
    calc _ = ∑ a, ∑ b, ∑ u, ∑ c, ∑ e, f u a b * asym K ![u, c, e] * G ![a, b, c, e] :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => comm3 _
      _ = ∑ u, ∑ a, ∑ b, ∑ c, ∑ e, f u a b * asym K ![u, c, e] * G ![a, b, c, e] := comm3 _
      _ = ∑ u, ∑ c, ∑ e, ∑ a, ∑ b, f u a b * asym K ![u, c, e] * G ![a, b, c, e] := by
          refine sum_congr rfl fun u _ => ?_
          exact (comm3 fun a b c => ∑ e, f u a b * asym K ![u, c, e] * G ![a, b, c, e]).trans
            (sum_congr rfl fun c _ => comm3 _)
      _ = _ := sum_congr rfl fun u _ => sum_congr rfl fun c _ => sum_congr rfl fun e _ =>
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h3 : ∑ w, asym K w * K w = 0 := by
    have e : ip (dext f (asym K)) (G : Ten n (2 + 2)) = 1 / (Nat.factorial 4 : ℝ) *
        (-(1 / (2 * (Nat.factorial 2 : ℝ))) *
          ∑ w : Fin 4 → Fin n, asym (con (p := 2) (q := 2) (ften f) (asym K)) w * G w) := by
      have d : ∀ w : Fin 4 → Fin n, dext f (asym K) w * G w = -(1 / (2 * (Nat.factorial 2 : ℝ))) *
          (asym (con (p := 2) (q := 2) (ften f) (asym K)) w * G w) := fun w => by
        rw [dext_eq, mul_assoc]
      show 1 / ((Nat.factorial 4 : ℕ) : ℝ) * ∑ w : Fin 4 → Fin n, dext f (asym K) w * G w = _
      rw [sum_congr rfl fun w _ => d w, ← mul_sum]
    rw [e, sum_asym_mul (q := 4) _ hG, h2] at h1
    have : (Nat.factorial 4 : ℝ) ≠ 0 := by positivity
    have : (Nat.factorial 2 : ℝ) ≠ 0 := by positivity
    simpa [*] using h1
  have h4 := sum_asym_mul K (alt_asym K)
  rw [show ∑ v, K v * asym K v = ∑ w, asym K w * K w from
    sum_congr rfl fun _ _ => mul_comm _ _, h3, mul_zero] at h4
  have := (sum_eq_zero_iff_of_nonneg fun w _ => mul_self_nonneg (asym K w)).1 h4 v (mem_univ _)
  exact mul_self_eq_zero.1 this

end QGdS
