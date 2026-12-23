import QGdSGL
import QGdSFourC
import QGdSWedge

/-! # Tools for T-duality along a central direction (written by gen/gen5.py): `d` and `∧` moved to the other side of the
inner product, sums with a distinguished direction, `e^c ∧ A`, antisymmetrisation in degree 5 -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {n p q m : ℕ} {f : Fin n → Fin n → Fin n → ℝ}

theorem ip_zero_left (B : Ten n q) : ip (0 : Ten n q) B = 0 := by simp [ip]
theorem ip_zero_right (A : Ten n q) : ip A (0 : Ten n q) = 0 := by simp [ip]
theorem zero_wedge (B : Ten n q) : wedge (0 : Ten n p) B = 0 := by funext v; simp [wedge, asym]
theorem dext_zero_form : dext f (0 : Ten n (m + 1)) = 0 := by funext v; simp [dext, asym]

/-! ## Adjoint formulas -/

theorem ip_dext (C : Ten n (m + 1)) {G : Ten n (2 + m)} (hG : Alt G) :
    ip (dext f C) G = -(1 / (2 * (m.factorial : ℝ))) * ∑ v, con (p := 2) (ften f) C v * G v := by
  have e : ∑ v, dext f C v * G v
      = -(1 / (2 * (m.factorial : ℝ))) * ∑ v, asym (con (p := 2) (ften f) C) v * G v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [dext_eq]; ring
  unfold ip; rw [e, sum_asym_mul _ hG]
  have : ((2 + m).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem adj_aux (f : Fin n → Fin n → Fin n → ℝ) (C : Ten n (m + 1)) (G : Ten n (m + 2)) :
    ∑ a, ∑ b, ∑ w : Fin m → Fin n, (∑ u, f u a b * C (Fin.cons u w)) * G (Fin.cons a (Fin.cons b w))
      = ∑ v : Fin (m + 1) → Fin n, C v * ∑ a, ∑ b, f (v 0) a b *
        G (Fin.cons a (Fin.cons b (Fin.tail v))) := by
  rw [sum_cons]
  simp only [Fin.cons_zero, Fin.tail_cons, sum_mul, mul_sum]
  calc _ = ∑ a, ∑ b, ∑ u, ∑ w : Fin m → Fin n,
          f u a b * C (Fin.cons u w) * G (Fin.cons a (Fin.cons b w)) :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ u, ∑ a, ∑ b, ∑ w : Fin m → Fin n,
          f u a b * C (Fin.cons u w) * G (Fin.cons a (Fin.cons b w)) := comm3 _
    _ = _ := sum_congr rfl fun u _ => (comm3 _).trans (sum_congr rfl fun w _ =>
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring)

theorem ip_wedge (A : Ten n p) (B : Ten n q) {G : Ten n (p + q)} (hG : Alt G) :
    ip (wedge A B) G = 1 / ((p.factorial : ℝ) * q.factorial) *
      ∑ u, ∑ w, A u * B w * G (Fin.append u w) := by
  have e : ∑ v, wedge A B v * G v = 1 / ((p.factorial : ℝ) * q.factorial) *
      ∑ v, asym (fun w => A (w ∘ Fin.castAdd q) * B (w ∘ Fin.natAdd p)) v * G v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by unfold wedge; ring
  have s := sum_append (fun (u : Fin p → Fin n) (w : Fin q → Fin n) => A u * B w * G (Fin.append u w))
  have t : ∀ v : Fin (p + q) → Fin n, Fin.append (v ∘ Fin.castAdd q) (v ∘ Fin.natAdd p) = v :=
    fun v => Fin.append_castAdd_natAdd
  simp only [t] at s
  unfold ip; rw [e, sum_asym_mul _ hG, s]
  have : ((p + q).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `⟨A ∧ B, G⟩ = (1/p!) ∑ A_u ⟨B, ι_u G⟩`. -/
theorem ip_wedge_l (A : Ten n p) (B : Ten n q) {G : Ten n (p + q)} (hG : Alt G) :
    ip (wedge A B) G = 1 / (p.factorial : ℝ) * ∑ u, A u * ip B (fun w => G (Fin.append u w)) := by
  rw [ip_wedge A B hG]; unfold ip
  simp only [mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div]; field_simp

theorem ip_wedge_r (A : Ten n p) (B : Ten n q) {G : Ten n (p + q)} (hG : Alt G) :
    ip (wedge A B) G = 1 / (q.factorial : ℝ) * ∑ w, B w * ip A (fun u => G (Fin.append u w)) := by
  rw [ip_wedge A B hG]; unfold ip
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div]; field_simp

theorem asym_zero (K : Ten n q) (h : ∀ C : Ten n q, Alt C → ∑ w, C w * K w = 0) (v) : asym K v = 0 := by
  have h3 := h (asym K) (alt_asym K)
  have h4 := sum_asym_mul K (alt_asym K)
  rw [show ∑ v, K v * asym K v = ∑ w, asym K w * K w from
    sum_congr rfl fun _ _ => mul_comm _ _, h3, mul_zero] at h4
  have := (sum_eq_zero_iff_of_nonneg fun w _ => mul_self_nonneg (asym K w)).1 h4 v (mem_univ _)
  exact mul_self_eq_zero.1 this

theorem sum_zero_of_asym (K : Ten n q) (h : ∀ v, asym K v = 0) {C : Ten n q} (hC : Alt C) :
    ∑ w, C w * K w = 0 := by
  have h4 := sum_asym_mul K hC
  simp only [h, zero_mul, sum_const_zero] at h4
  have : (q.factorial : ℝ) ≠ 0 := by positivity
  have := (mul_eq_zero.1 h4.symm).resolve_left this
  rw [← this]; exact sum_congr rfl fun _ _ => mul_comm _ _

theorem app31 {G : Ten n 4} (hG : Alt G) (u : Fin 3 → Fin n) (i) :
    G (Fin.append u ![i] : Fin (3 + 1) → Fin n) = -G (Fin.cons i u) := by
  have e : (Fin.append u ![i] : Fin 4 → Fin n) = Fin.cons i u ∘ finRotate 4 := by
    funext k; fin_cases k <;> rfl
  have s : sg (finRotate 4) = -1 := by
    have h : Equiv.Perm.sign (finRotate 4) = -1 := (sign_finRotate 4).trans (by decide)
    unfold sg; rw [h]; norm_num
  show G (Fin.append u ![i] : Fin 4 → Fin n) = _
  rw [e, hG, s]; ring

theorem app32 {G : Ten n 5} (hG : Alt G) (u : Fin 3 → Fin n) (i j) :
    G (Fin.append u ![i, j] : Fin (3 + 2) → Fin n) = G (Fin.cons i (Fin.cons j u)) := by
  have e : (Fin.append u ![i, j] : Fin 5 → Fin n)
      = (Fin.cons i (Fin.cons j u) ∘ finRotate 5) ∘ finRotate 5 := by
    funext k; fin_cases k <;> rfl
  have s : sg (finRotate 5) = 1 := by
    have h : Equiv.Perm.sign (finRotate 5) = 1 := (sign_finRotate 5).trans (by decide)
    unfold sg; rw [h]; norm_num
  show G (Fin.append u ![i, j] : Fin 5 → Fin n) = _
  rw [e, hG, hG, s]; ring

/-! ## Sums with a distinguished direction -/

theorem sum_except {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) (g h : ι → ℝ)
    (e : ∀ u, u ≠ c → g u = h u) : ∑ u, g u = ∑ u, h u + (g c - h c) := by
  have : ∑ u, (g u - h u) = g c - h c := sum_eq_single c (fun u _ hu => by rw [e u hu, sub_self]) (by simp)
  rw [sum_sub_distrib] at this; linarith

theorem sum_leg {S : (Fin (m + 1) → Fin n) → ℝ} (sy : ∀ v (σ : Equiv.Perm (Fin (m + 1))), S (v ∘ σ) = S v)
    (re : ∀ v (i j : Fin (m + 1)), i ≠ j → v i = v j → S v = 0) (x : Fin n) :
    ∑ v, S v = (m + 1) * ∑ u, S (Fin.cons x u) + ∑ v, if (∃ i, v i = x) then 0 else S v := by
  have c : ∑ v, ∑ i, (if v i = x then S v else 0) = (m + 1) * ∑ u, S (Fin.cons x u) := by
    rw [sum_comm]
    have h0 : ∑ v : Fin (m + 1) → Fin n, (if v 0 = x then S v else 0) = ∑ u, S (Fin.cons x u) := by
      rw [sum_cons]; simp only [Fin.cons_zero]
      rw [sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]; simp
    have : ∀ i : Fin (m + 1), ∑ v : Fin (m + 1) → Fin n, (if v i = x then S v else 0)
        = ∑ u, S (Fin.cons x u) := by
      intro i
      rw [← h0]
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl _)) _ _ fun v => ?_
      have : (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl (Fin n))) v = v ∘ Equiv.swap 0 i := by
        ext; simp
      rw [this, sy]; simp
    simp_rw [this]; simp
  have p : ∀ v, S v = ∑ i, (if v i = x then S v else 0) + if (∃ i, v i = x) then 0 else S v := by
    intro v
    by_cases h : ∃ i, v i = x
    · obtain ⟨i, hi⟩ := h
      rw [if_pos ⟨i, hi⟩, sum_eq_single i, if_pos hi, add_zero]
      · intro j _ hj
        split_ifs with h
        · exact re v j i hj (h.trans hi.symm)
        · rfl
      · simp
    · rw [if_neg h]; push Not at h
      rw [sum_eq_zero fun i _ => if_neg (h i), zero_add]
  rw [← c, ← sum_add_distrib]; exact sum_congr rfl fun v _ => p v

theorem ip_leg {A B : Ten n (m + 1)} (hA : Alt A) (hB : Alt B) (x : Fin n) :
    ip A B = cip A B x x + 1 / ((m + 1).factorial : ℝ) * ∑ v, if (∃ i, v i = x) then 0 else A v * B v := by
  have h := sum_leg (S := fun v => A v * B v) (fun v σ => by
    show A (v ∘ σ) * B (v ∘ σ) = _
    rw [hA, hB]; linear_combination A v * B v * sg_mul_self σ)
    (fun v i j hij e => by show A v * B v = 0; rw [hA.eq_zero hij e, zero_mul]) x
  unfold ip cip
  rw [h, Nat.factorial_succ]; push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Two inner products whose integrands agree away from the direction `x`. -/
theorem ip_nc {A B A' B' : Ten n (m + 1)} (hA : Alt A) (hB : Alt B) (hA' : Alt A') (hB' : Alt B') (x : Fin n)
    (h : ∀ v, (∀ i, v i ≠ x) → A v * B v = A' v * B' v) :
    ip A B = ip A' B' + cip A B x x - cip A' B' x x := by
  rw [ip_leg hA hB x, ip_leg hA' hB' x]
  have : ∑ v, (if (∃ i, v i = x) then 0 else A v * B v) = ∑ v, if (∃ i, v i = x) then 0 else A' v * B' v :=
    sum_congr rfl fun v _ => by
      split_ifs with hv
      · rfl
      · push Not at hv; exact h v hv
  rw [this]; ring

theorem ip_cut {A B : Ten n (m + 1)} (hA : Alt A) (hB : Alt B) (x : Fin n)
    (h : ∀ v, (∀ i, v i ≠ x) → A v * B v = 0) : ip A B = cip A B x x := by
  rw [ip_leg hA hB x, sum_eq_zero, mul_zero, add_zero]
  intro v _; split_ifs with hv
  · rfl
  · push Not at hv; exact h v hv

/-! ## `e^c ∧ A` -/

/-- `e^c ∧ A`. -/
noncomputable def eW (c : Fin n) (A : Ten n m) : Ten n (m + 1) := fun v => 1 / (m.factorial : ℝ) *
  asym (fun w => (if w 0 = c then 1 else 0) * A (Fin.tail w)) v

theorem alt_smul {A : Ten n q} (r : ℝ) (hA : Alt A) : Alt (fun v => r * A v) := fun v σ => by
  show r * A (v ∘ σ) = _; rw [hA]; ring
theorem alt_add {A B : Ten n q} (hA : Alt A) (hB : Alt B) : Alt (fun v => A v + B v) := fun v σ => by
  show A (v ∘ σ) + B (v ∘ σ) = _; rw [hA, hB]; ring
theorem alt_sub {A B : Ten n q} (hA : Alt A) (hB : Alt B) : Alt (fun v => A v - B v) := fun v σ => by
  show A (v ∘ σ) - B (v ∘ σ) = _; rw [hA, hB]; ring
theorem alt_zero : Alt (0 : Ten n q) := fun v σ => by simp

theorem alt_eW (c : Fin n) (A : Ten n m) : Alt (eW c A) := alt_smul _ (alt_asym _)

theorem eW_apply (c : Fin n) {A : Ten n m} (hA : Alt A) (v) : eW c A v = ∑ p : Fin (m + 1),
    (if p = 0 then 1 else -1) * ((if v p = c then 1 else 0) * A (fun x => v (Equiv.swap 0 p x.succ))) := by
  unfold eW
  rw [asym_succ, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have e : (fun w : Fin m → Fin n => (if (Fin.cons (v p) w : Fin (m + 1) → Fin n) 0 = c then (1 : ℝ) else 0)
      * A (Fin.tail (Fin.cons (v p) w : Fin (m + 1) → Fin n)))
      = fun w => (if v p = c then (1 : ℝ) else 0) * A w := by
    funext w; rw [Fin.cons_zero, Fin.tail_cons]
  rw [e, asym_alt (alt_smul _ hA)]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem eW_nc (c : Fin n) {A : Ten n m} (hA : Alt A) {v} (h : ∀ i, v i ≠ c) : eW c A v = 0 := by
  rw [eW_apply c hA]; exact sum_eq_zero fun p _ => by rw [if_neg (h p)]; ring

theorem eW_cons (c : Fin n) {A : Ten n m} (hA : Alt A) {u : Fin m → Fin n} (h : ∀ i, u i ≠ c) :
    eW c A (Fin.cons c u) = A u := by
  rw [eW_apply c hA, sum_eq_single 0]
  · simp
  · intro p _ hp
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hp
    rw [Fin.cons_succ, if_neg (h j)]; ring
  · simp

theorem eW_cons_zero (c : Fin n) {A : Ten n m} {u : Fin m → Fin n} (h : ∃ i, u i = c) :
    eW c A (Fin.cons c u) = 0 := by
  obtain ⟨i, hi⟩ := h
  exact (alt_eW c A).eq_zero (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm (by simp [hi])

/-! ## Degrees 4 and 5 -/

theorem asymA13 (U : Ten n 4) (hU : ∀ x, Alt (fun w : Fin 3 → Fin n => U (Fin.cons x w))) (v) :
    asym U v = 6 * (U ![v 0, v 1, v 2, v 3] - U ![v 1, v 0, v 2, v 3] - U ![v 2, v 1, v 0, v 3]
      - U ![v 3, v 1, v 2, v 0]) := by
  rw [asym_succ, Fin.sum_univ_four, asym_alt (hU _), asym_alt (hU _), asym_alt (hU _), asym_alt (hU _)]
  have k : ∀ p : Fin 4, ∀ u : Fin 3 → Fin n, U (Fin.cons (v p) u) = U ![v p, u 0, u 1, u 2] := by
    intro p u; congr 1; funext i; fin_cases i <;> rfl
  simp only [k]
  change (if (0 : Fin 4) = 0 then (1 : ℝ) else -1) * (((Nat.factorial 3 : ℕ) : ℝ) * U ![v 0, v 1, v 2, v 3])
    + (if (1 : Fin 4) = 0 then (1 : ℝ) else -1) * (((Nat.factorial 3 : ℕ) : ℝ) * U ![v 1, v 0, v 2, v 3])
    + (if (2 : Fin 4) = 0 then (1 : ℝ) else -1) * (((Nat.factorial 3 : ℕ) : ℝ) * U ![v 2, v 1, v 0, v 3])
    + (if (3 : Fin 4) = 0 then (1 : ℝ) else -1) * (((Nat.factorial 3 : ℕ) : ℝ) * U ![v 3, v 1, v 2, v 0]) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [Nat.factorial]; push_cast; ring

theorem asymA23 (T : Ten n 5) (h1 : ∀ a b c d e, T ![a, b, c, d, e] = -T ![b, a, c, d, e])
    (h2 : ∀ a b c d e, T ![a, b, c, d, e] = -T ![a, b, d, c, e])
    (h3 : ∀ a b c d e, T ![a, b, c, d, e] = -T ![a, b, c, e, d])
    (hT : ∀ x y, Alt (fun w : Fin 3 → Fin n => T (Fin.cons x (Fin.cons y w)))) (a b c d e) :
    asym T ![a, b, c, d, e] = 12 * (T ![a, b, c, d, e] - T ![a, c, b, d, e] + T ![a, d, b, c, e] - T ![a, e, b, c, d] + T ![b, c, a, d, e] - T ![b, d, a, c, e] + T ![b, e, a, c, d] + T ![c, d, a, b, e] - T ![c, e, a, b, d] + T ![d, e, a, b, c]) := by
  rw [asym_succ, Fin.sum_univ_five, asymA13 _ (hT _), asymA13 _ (hT _), asymA13 _ (hT _), asymA13 _ (hT _),
    asymA13 _ (hT _)]
  change (if (0 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (T ![a, b, c, d, e] - T ![a, c, b, d, e] - T ![a, d, c, b, e] - T ![a, e, c, d, b]))
    + (if (1 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (T ![b, a, c, d, e] - T ![b, c, a, d, e] - T ![b, d, c, a, e] - T ![b, e, c, d, a]))
    + (if (2 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (T ![c, b, a, d, e] - T ![c, a, b, d, e] - T ![c, d, a, b, e] - T ![c, e, a, d, b]))
    + (if (3 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (T ![d, b, c, a, e] - T ![d, c, b, a, e] - T ![d, a, c, b, e] - T ![d, e, c, a, b]))
    + (if (4 : Fin 5) = 0 then (1 : ℝ) else -1) * (6 * (T ![e, b, c, d, a] - T ![e, c, b, d, a] - T ![e, d, c, b, a] - T ![e, a, c, d, b])) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have k0 : T ![a, d, c, b, e] = -T ![a, d, b, c, e] := by linarith [h2 a d c b e]
  have k1 : T ![a, e, c, d, b] = T ![a, e, b, c, d] := by linarith [h3 a e c d b, h2 a e c b d]
  have k2 : T ![b, a, c, d, e] = -T ![a, b, c, d, e] := by linarith [h1 b a c d e]
  have k3 : T ![b, d, c, a, e] = -T ![b, d, a, c, e] := by linarith [h2 b d c a e]
  have k4 : T ![b, e, c, d, a] = T ![b, e, a, c, d] := by linarith [h3 b e c d a, h2 b e c a d]
  have k5 : T ![c, b, a, d, e] = -T ![b, c, a, d, e] := by linarith [h1 c b a d e]
  have k6 : T ![c, a, b, d, e] = -T ![a, c, b, d, e] := by linarith [h1 c a b d e]
  have k7 : T ![c, e, a, d, b] = -T ![c, e, a, b, d] := by linarith [h3 c e a d b]
  have k8 : T ![d, b, c, a, e] = T ![b, d, a, c, e] := by linarith [h1 d b c a e, h2 b d c a e]
  have k9 : T ![d, c, b, a, e] = T ![c, d, a, b, e] := by linarith [h1 d c b a e, h2 c d b a e]
  have k10 : T ![d, a, c, b, e] = T ![a, d, b, c, e] := by linarith [h1 d a c b e, h2 a d c b e]
  have k11 : T ![d, e, c, a, b] = T ![d, e, a, b, c] := by linarith [h2 d e c a b, h3 d e a c b]
  have k12 : T ![e, b, c, d, a] = -T ![b, e, a, c, d] := by linarith [h1 e b c d a, h3 b e c d a, h2 b e c a d]
  have k13 : T ![e, c, b, d, a] = -T ![c, e, a, b, d] := by linarith [h1 e c b d a, h3 c e b d a, h2 c e b a d]
  have k14 : T ![e, d, c, b, a] = T ![d, e, a, b, c] := by linarith [h1 e d c b a, h2 d e c b a, h3 d e b c a, h2 d e b a c]
  have k15 : T ![e, a, c, d, b] = -T ![a, e, b, c, d] := by linarith [h1 e a c d b, h3 a e c d b, h2 a e c b d]
  rw [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]; ring

theorem dextA4 (hf : ∀ a b c, f a b c = -f a c b) {G : Ten n 4} (hG : Alt G) (a b c d e) :
    dext f G ![a, b, c, d, e] = -((∑ u, f u a b * G ![u, c, d, e]) - (∑ u, f u a c * G ![u, b, d, e]) + (∑ u, f u a d * G ![u, b, c, e]) - (∑ u, f u a e * G ![u, b, c, d]) + (∑ u, f u b c * G ![u, a, d, e]) - (∑ u, f u b d * G ![u, a, c, e]) + (∑ u, f u b e * G ![u, a, c, d]) + (∑ u, f u c d * G ![u, a, b, e]) - (∑ u, f u c e * G ![u, a, b, d]) + (∑ u, f u d e * G ![u, a, b, c])) := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 5, T = con (p := 2) (q := 3) (ften f) G := ⟨_, rfl⟩
  have s : ∀ a b c d e, T ![a, b, c, d, e] = ∑ u, f u a b * G ![u, c, d, e] := by
    intro a b c d e; rw [hT]; unfold con
    refine sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg G (funext fun i => ?_))
    fin_cases i <;> rfl
  have s' : ∀ x y (w : Fin 3 → Fin n), T (Fin.cons x (Fin.cons y w)) = ∑ u, f u x y * G (Fin.cons u w) := by
    intro x y w; rw [hT]; unfold con
    refine sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg G (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [dext_eq]
  show -(1 / (2 * ((Nat.factorial 3 : ℕ) : ℝ))) * asym (con (p := 2) (q := 3) (ften f) G) ![a, b, c, d, e] = _
  rw [← hT, asymA23 T]
  · simp only [s]; simp only [Nat.factorial]; push_cast; ring
  · intro a b c d e; rw [s, s, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by rw [hf u a b]; ring
  · intro a b c d e; rw [s, s, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by rw [hG.s4b u c d e]; ring
  · intro a b c d e; rw [s, s, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by rw [hG.s4c u c d e]; ring
  · intro x y v σ
    show T (Fin.cons x (Fin.cons y (v ∘ σ))) = sg σ * T (Fin.cons x (Fin.cons y v))
    rw [s', s', mul_sum]
    exact sum_congr rfl fun u _ => by
      have := (hG.contract u) v σ
      simp only at this
      rw [this]; ring

theorem wedgeA31 {A : Ten n 3} (hA : Alt A) (B : Ten n 1) (a b c e : Fin n) :
    wedge A B ![a, b, c, e] = A ![a, b, c] * B ![e] - A ![a, b, e] * B ![c] + A ![a, c, e] * B ![b]
      - A ![b, c, e] * B ![a] := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 4, T = fun w => A (w ∘ Fin.castAdd 1) * B (w ∘ Fin.natAdd 3) := ⟨_, rfl⟩
  have s : ∀ a b c e, T ![a, b, c, e] = A ![a, b, c] * B ![e] := by
    intro a b c e
    rw [hT]
    exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
      (congrArg B (funext fun i => by fin_cases i; rfl))
  have h : wedge A B ![a, b, c, e]
      = 1 / (((Nat.factorial 3 : ℕ) : ℝ) * ((Nat.factorial 1 : ℕ) : ℝ)) * asym T ![a, b, c, e] := by
    rw [hT]; rfl
  rw [h, asym_succ, Fin.sum_univ_four, asym_three, asym_three, asym_three, asym_three]
  change _ * ((if (0 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![a, b, c, e] - T ![a, b, e, c] - T ![a, c, b, e] + T ![a, c, e, b] - T ![a, e, c, b] + T ![a, e, b, c])
    + (if (1 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![b, a, c, e] - T ![b, a, e, c] - T ![b, c, a, e] + T ![b, c, e, a] - T ![b, e, c, a] + T ![b, e, a, c])
    + (if (2 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![c, b, a, e] - T ![c, b, e, a] - T ![c, a, b, e] + T ![c, a, e, b] - T ![c, e, a, b] + T ![c, e, b, a])
    + (if (3 : Fin 4) = 0 then (1 : ℝ) else -1) * (T ![e, b, c, a] - T ![e, b, a, c] - T ![e, c, b, a] + T ![e, c, a, b] - T ![e, a, c, b] + T ![e, a, b, c])) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [s]
  have a0 : A ![a, c, b] = -A ![a, b, c] := by linarith [hA.s3b a c b]
  have a1 : A ![b, a, c] = -A ![a, b, c] := by linarith [hA.s3a b a c]
  have a2 : A ![b, c, a] = A ![a, b, c] := by linarith [hA.s3b b c a, hA.s3a b a c]
  have a3 : A ![c, a, b] = A ![a, b, c] := by linarith [hA.s3a c a b, hA.s3b a c b]
  have a4 : A ![c, b, a] = -A ![a, b, c] := by linarith [hA.s3a c b a, hA.s3b b c a, hA.s3a b a c]
  have a5 : A ![a, e, b] = -A ![a, b, e] := by linarith [hA.s3b a e b]
  have a6 : A ![b, a, e] = -A ![a, b, e] := by linarith [hA.s3a b a e]
  have a7 : A ![b, e, a] = A ![a, b, e] := by linarith [hA.s3b b e a, hA.s3a b a e]
  have a8 : A ![e, a, b] = A ![a, b, e] := by linarith [hA.s3a e a b, hA.s3b a e b]
  have a9 : A ![e, b, a] = -A ![a, b, e] := by linarith [hA.s3a e b a, hA.s3b b e a, hA.s3a b a e]
  have a10 : A ![a, e, c] = -A ![a, c, e] := by linarith [hA.s3b a e c]
  have a11 : A ![c, a, e] = -A ![a, c, e] := by linarith [hA.s3a c a e]
  have a12 : A ![c, e, a] = A ![a, c, e] := by linarith [hA.s3b c e a, hA.s3a c a e]
  have a13 : A ![e, a, c] = A ![a, c, e] := by linarith [hA.s3a e a c, hA.s3b a e c]
  have a14 : A ![e, c, a] = -A ![a, c, e] := by linarith [hA.s3a e c a, hA.s3b c e a, hA.s3a c a e]
  have a15 : A ![b, e, c] = -A ![b, c, e] := by linarith [hA.s3b b e c]
  have a16 : A ![c, b, e] = -A ![b, c, e] := by linarith [hA.s3a c b e]
  have a17 : A ![c, e, b] = A ![b, c, e] := by linarith [hA.s3b c e b, hA.s3a c b e]
  have a18 : A ![e, b, c] = A ![b, c, e] := by linarith [hA.s3a e b c, hA.s3b b e c]
  have a19 : A ![e, c, b] = -A ![b, c, e] := by linarith [hA.s3a e c b, hA.s3b c e b, hA.s3a c b e]
  simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]
  simp only [Nat.factorial]; push_cast; ring

theorem wedgeA32 {A : Ten n 3} {B : Ten n 2} (hA : Alt A) (hB : Alt B) (a b c d e : Fin n) :
    wedge A B ![a, b, c, d, e] = A ![a, b, c] * B ![d, e] - A ![a, b, d] * B ![c, e] + A ![a, b, e] * B ![c, d] + A ![a, c, d] * B ![b, e] - A ![a, c, e] * B ![b, d] + A ![a, d, e] * B ![b, c] - A ![b, c, d] * B ![a, e] + A ![b, c, e] * B ![a, d] - A ![b, d, e] * B ![a, c] + A ![c, d, e] * B ![a, b] := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 5, T = fun w => A (w ∘ Fin.castAdd 2) * B (w ∘ Fin.natAdd 3) := ⟨_, rfl⟩
  have s : ∀ a b c d e, T ![a, b, c, d, e] = A ![a, b, c] * B ![d, e] := by
    intro a b c d e
    rw [hT]
    exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
      (congrArg B (funext fun i => by fin_cases i <;> rfl))
  have h : wedge A B ![a, b, c, d, e]
      = 1 / (((Nat.factorial 3 : ℕ) : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ)) * asym T ![a, b, c, d, e] := by
    rw [hT]; rfl
  have g1 : ∀ x a b c e, (fun w : Fin 4 → Fin n => T (Fin.cons x w)) ![a, b, c, e]
      = -(fun w : Fin 4 → Fin n => T (Fin.cons x w)) ![b, a, c, e] := by
    intro x a b c e
    show T ![x, a, b, c, e] = -T ![x, b, a, c, e]
    rw [s, s, hA.s3b x a b]; ring
  have g2 : ∀ x a b c e, (fun w : Fin 4 → Fin n => T (Fin.cons x w)) ![a, b, c, e]
      = -(fun w : Fin 4 → Fin n => T (Fin.cons x w)) ![a, b, e, c] := by
    intro x a b c e
    show T ![x, a, b, c, e] = -T ![x, a, b, e, c]
    rw [s, s, hB.two c e]; ring
  have r4 : ∀ x (v : Fin 4 → Fin n), asym (fun w : Fin 4 → Fin n => T (Fin.cons x w)) v
      = 4 * (T ![x, v 0, v 1, v 2, v 3] - T ![x, v 0, v 2, v 1, v 3] + T ![x, v 0, v 3, v 1, v 2]
      + T ![x, v 1, v 2, v 0, v 3] - T ![x, v 1, v 3, v 0, v 2] + T ![x, v 2, v 3, v 0, v 1]) := by
    intro x v
    have hv : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    rw [hv]; exact asym_four _ (g1 x) (g2 x) _ _ _ _
  rw [h, asym_succ, Fin.sum_univ_five, r4, r4, r4, r4, r4]
  change _ * ((if (0 : Fin 5) = 0 then (1 : ℝ) else -1) * (4 * (T ![a, b, c, d, e] - T ![a, b, d, c, e] + T ![a, b, e, c, d] + T ![a, c, d, b, e] - T ![a, c, e, b, d] + T ![a, d, e, b, c]))
    + (if (1 : Fin 5) = 0 then (1 : ℝ) else -1) * (4 * (T ![b, a, c, d, e] - T ![b, a, d, c, e] + T ![b, a, e, c, d] + T ![b, c, d, a, e] - T ![b, c, e, a, d] + T ![b, d, e, a, c]))
    + (if (2 : Fin 5) = 0 then (1 : ℝ) else -1) * (4 * (T ![c, b, a, d, e] - T ![c, b, d, a, e] + T ![c, b, e, a, d] + T ![c, a, d, b, e] - T ![c, a, e, b, d] + T ![c, d, e, b, a]))
    + (if (3 : Fin 5) = 0 then (1 : ℝ) else -1) * (4 * (T ![d, b, c, a, e] - T ![d, b, a, c, e] + T ![d, b, e, c, a] + T ![d, c, a, b, e] - T ![d, c, e, b, a] + T ![d, a, e, b, c]))
    + (if (4 : Fin 5) = 0 then (1 : ℝ) else -1) * (4 * (T ![e, b, c, d, a] - T ![e, b, d, c, a] + T ![e, b, a, c, d] + T ![e, c, d, b, a] - T ![e, c, a, b, d] + T ![e, d, a, b, c]))) = _
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [s]
  have a0 : A ![a, c, b] = -A ![a, b, c] := by linarith [hA.s3b a c b]
  have a1 : A ![b, a, c] = -A ![a, b, c] := by linarith [hA.s3a b a c]
  have a2 : A ![b, c, a] = A ![a, b, c] := by linarith [hA.s3b b c a, hA.s3a b a c]
  have a3 : A ![c, a, b] = A ![a, b, c] := by linarith [hA.s3a c a b, hA.s3b a c b]
  have a4 : A ![c, b, a] = -A ![a, b, c] := by linarith [hA.s3a c b a, hA.s3b b c a, hA.s3a b a c]
  have a5 : A ![a, d, b] = -A ![a, b, d] := by linarith [hA.s3b a d b]
  have a6 : A ![b, a, d] = -A ![a, b, d] := by linarith [hA.s3a b a d]
  have a7 : A ![b, d, a] = A ![a, b, d] := by linarith [hA.s3b b d a, hA.s3a b a d]
  have a8 : A ![d, a, b] = A ![a, b, d] := by linarith [hA.s3a d a b, hA.s3b a d b]
  have a9 : A ![d, b, a] = -A ![a, b, d] := by linarith [hA.s3a d b a, hA.s3b b d a, hA.s3a b a d]
  have a10 : A ![a, e, b] = -A ![a, b, e] := by linarith [hA.s3b a e b]
  have a11 : A ![b, a, e] = -A ![a, b, e] := by linarith [hA.s3a b a e]
  have a12 : A ![b, e, a] = A ![a, b, e] := by linarith [hA.s3b b e a, hA.s3a b a e]
  have a13 : A ![e, a, b] = A ![a, b, e] := by linarith [hA.s3a e a b, hA.s3b a e b]
  have a14 : A ![e, b, a] = -A ![a, b, e] := by linarith [hA.s3a e b a, hA.s3b b e a, hA.s3a b a e]
  have a15 : A ![a, d, c] = -A ![a, c, d] := by linarith [hA.s3b a d c]
  have a16 : A ![c, a, d] = -A ![a, c, d] := by linarith [hA.s3a c a d]
  have a17 : A ![c, d, a] = A ![a, c, d] := by linarith [hA.s3b c d a, hA.s3a c a d]
  have a18 : A ![d, a, c] = A ![a, c, d] := by linarith [hA.s3a d a c, hA.s3b a d c]
  have a19 : A ![d, c, a] = -A ![a, c, d] := by linarith [hA.s3a d c a, hA.s3b c d a, hA.s3a c a d]
  have a20 : A ![a, e, c] = -A ![a, c, e] := by linarith [hA.s3b a e c]
  have a21 : A ![c, a, e] = -A ![a, c, e] := by linarith [hA.s3a c a e]
  have a22 : A ![c, e, a] = A ![a, c, e] := by linarith [hA.s3b c e a, hA.s3a c a e]
  have a23 : A ![e, a, c] = A ![a, c, e] := by linarith [hA.s3a e a c, hA.s3b a e c]
  have a24 : A ![e, c, a] = -A ![a, c, e] := by linarith [hA.s3a e c a, hA.s3b c e a, hA.s3a c a e]
  have a25 : A ![a, e, d] = -A ![a, d, e] := by linarith [hA.s3b a e d]
  have a26 : A ![d, a, e] = -A ![a, d, e] := by linarith [hA.s3a d a e]
  have a27 : A ![d, e, a] = A ![a, d, e] := by linarith [hA.s3b d e a, hA.s3a d a e]
  have a28 : A ![e, a, d] = A ![a, d, e] := by linarith [hA.s3a e a d, hA.s3b a e d]
  have a29 : A ![e, d, a] = -A ![a, d, e] := by linarith [hA.s3a e d a, hA.s3b d e a, hA.s3a d a e]
  have a30 : A ![b, d, c] = -A ![b, c, d] := by linarith [hA.s3b b d c]
  have a31 : A ![c, b, d] = -A ![b, c, d] := by linarith [hA.s3a c b d]
  have a32 : A ![c, d, b] = A ![b, c, d] := by linarith [hA.s3b c d b, hA.s3a c b d]
  have a33 : A ![d, b, c] = A ![b, c, d] := by linarith [hA.s3a d b c, hA.s3b b d c]
  have a34 : A ![d, c, b] = -A ![b, c, d] := by linarith [hA.s3a d c b, hA.s3b c d b, hA.s3a c b d]
  have a35 : A ![b, e, c] = -A ![b, c, e] := by linarith [hA.s3b b e c]
  have a36 : A ![c, b, e] = -A ![b, c, e] := by linarith [hA.s3a c b e]
  have a37 : A ![c, e, b] = A ![b, c, e] := by linarith [hA.s3b c e b, hA.s3a c b e]
  have a38 : A ![e, b, c] = A ![b, c, e] := by linarith [hA.s3a e b c, hA.s3b b e c]
  have a39 : A ![e, c, b] = -A ![b, c, e] := by linarith [hA.s3a e c b, hA.s3b c e b, hA.s3a c b e]
  have a40 : A ![b, e, d] = -A ![b, d, e] := by linarith [hA.s3b b e d]
  have a41 : A ![d, b, e] = -A ![b, d, e] := by linarith [hA.s3a d b e]
  have a42 : A ![d, e, b] = A ![b, d, e] := by linarith [hA.s3b d e b, hA.s3a d b e]
  have a43 : A ![e, b, d] = A ![b, d, e] := by linarith [hA.s3a e b d, hA.s3b b e d]
  have a44 : A ![e, d, b] = -A ![b, d, e] := by linarith [hA.s3a e d b, hA.s3b d e b, hA.s3a d b e]
  have a45 : A ![c, e, d] = -A ![c, d, e] := by linarith [hA.s3b c e d]
  have a46 : A ![d, c, e] = -A ![c, d, e] := by linarith [hA.s3a d c e]
  have a47 : A ![d, e, c] = A ![c, d, e] := by linarith [hA.s3b d e c, hA.s3a d c e]
  have a48 : A ![e, c, d] = A ![c, d, e] := by linarith [hA.s3a e c d, hA.s3b c e d]
  have a49 : A ![e, d, c] = -A ![c, d, e] := by linarith [hA.s3a e d c, hA.s3b d e c, hA.s3a d c e]
  have b0 : B ![b, a] = -B ![a, b] := hB.two _ _
  have b1 : B ![c, a] = -B ![a, c] := hB.two _ _
  have b2 : B ![d, a] = -B ![a, d] := hB.two _ _
  have b3 : B ![e, a] = -B ![a, e] := hB.two _ _
  have b4 : B ![c, b] = -B ![b, c] := hB.two _ _
  have b5 : B ![d, b] = -B ![b, d] := hB.two _ _
  have b6 : B ![e, b] = -B ![b, e] := hB.two _ _
  have b7 : B ![d, c] = -B ![c, d] := hB.two _ _
  have b8 : B ![e, c] = -B ![c, e] := hB.two _ _
  have b9 : B ![e, d] = -B ![d, e] := hB.two _ _
  simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  simp only [Nat.factorial]; push_cast; ring

theorem adj0 (C : Ten n 1) {G : Ten n 2} (hG : Alt G) :
    ip (dext f C) (G : Ten n (2 + 0)) = -(1 / 2) * ∑ w, C w * ∑ a, ∑ b, f (w 0) a b * G ![a, b] := by
  have h := adj_aux f C G
  have e1 : ∑ v : Fin (2 + 0) → Fin n, con (p := 2) (q := 0) (ften f) C v * (G : Ten n (2 + 0)) v
      = ∑ a, ∑ b, ∑ w : Fin 0 → Fin n, (∑ u, f u a b * C (Fin.cons u w)) * G (Fin.cons a (Fin.cons b w)) := by
    show ∑ v : Fin 2 → Fin n, con (p := 2) (q := 0) (ften f) C v * G v = _
    rw [sum_cons]; refine sum_congr rfl fun a _ => ?_
    rw [sum_cons]; refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    refine congrArg₂ (· * ·) ?_ rfl
    unfold con
    refine sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg C (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [ip_dext C (G := G) hG, e1, h]
  refine congrArg₂ (· * ·) (by norm_num [Nat.factorial]) (sum_congr rfl fun w _ => ?_)
  refine congrArg₂ (· * ·) rfl (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  refine congrArg₂ (· * ·) rfl (congrArg G (funext fun i => ?_))
  fin_cases i <;> rfl

theorem adj1 (C : Ten n 2) {G : Ten n 3} (hG : Alt G) :
    ip (dext f C) (G : Ten n (2 + 1)) = -(1 / 2) * ∑ w, C w * ∑ a, ∑ b, f (w 0) a b * G ![a, b, w 1] := by
  have h := adj_aux f C G
  have e1 : ∑ v : Fin (2 + 1) → Fin n, con (p := 2) (q := 1) (ften f) C v * (G : Ten n (2 + 1)) v
      = ∑ a, ∑ b, ∑ w : Fin 1 → Fin n, (∑ u, f u a b * C (Fin.cons u w)) * G (Fin.cons a (Fin.cons b w)) := by
    show ∑ v : Fin 3 → Fin n, con (p := 2) (q := 1) (ften f) C v * G v = _
    rw [sum_cons]; refine sum_congr rfl fun a _ => ?_
    rw [sum_cons]; refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    refine congrArg₂ (· * ·) ?_ rfl
    unfold con
    refine sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg C (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [ip_dext C (G := G) hG, e1, h]
  refine congrArg₂ (· * ·) (by norm_num [Nat.factorial]) (sum_congr rfl fun w _ => ?_)
  refine congrArg₂ (· * ·) rfl (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  refine congrArg₂ (· * ·) rfl (congrArg G (funext fun i => ?_))
  fin_cases i <;> rfl

theorem adj2 (C : Ten n 3) {G : Ten n 4} (hG : Alt G) :
    ip (dext f C) (G : Ten n (2 + 2)) = -(1 / 4) * ∑ w, C w * ∑ a, ∑ b, f (w 0) a b * G ![a, b, w 1, w 2] := by
  have h := adj_aux f C G
  have e1 : ∑ v : Fin (2 + 2) → Fin n, con (p := 2) (q := 2) (ften f) C v * (G : Ten n (2 + 2)) v
      = ∑ a, ∑ b, ∑ w : Fin 2 → Fin n, (∑ u, f u a b * C (Fin.cons u w)) * G (Fin.cons a (Fin.cons b w)) := by
    show ∑ v : Fin 4 → Fin n, con (p := 2) (q := 2) (ften f) C v * G v = _
    rw [sum_cons]; refine sum_congr rfl fun a _ => ?_
    rw [sum_cons]; refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    refine congrArg₂ (· * ·) ?_ rfl
    unfold con
    refine sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg C (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [ip_dext C (G := G) hG, e1, h]
  refine congrArg₂ (· * ·) (by norm_num [Nat.factorial]) (sum_congr rfl fun w _ => ?_)
  refine congrArg₂ (· * ·) rfl (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  refine congrArg₂ (· * ·) rfl (congrArg G (funext fun i => ?_))
  fin_cases i <;> rfl

theorem adj3 (C : Ten n 4) {G : Ten n 5} (hG : Alt G) :
    ip (dext f C) (G : Ten n (2 + 3)) = -(1 / 12) * ∑ w, C w * ∑ a, ∑ b, f (w 0) a b * G ![a, b, w 1, w 2, w 3] := by
  have h := adj_aux f C G
  have e1 : ∑ v : Fin (2 + 3) → Fin n, con (p := 2) (q := 3) (ften f) C v * (G : Ten n (2 + 3)) v
      = ∑ a, ∑ b, ∑ w : Fin 3 → Fin n, (∑ u, f u a b * C (Fin.cons u w)) * G (Fin.cons a (Fin.cons b w)) := by
    show ∑ v : Fin 5 → Fin n, con (p := 2) (q := 3) (ften f) C v * G v = _
    rw [sum_cons]; refine sum_congr rfl fun a _ => ?_
    rw [sum_cons]; refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    refine congrArg₂ (· * ·) ?_ rfl
    unfold con
    refine sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg C (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [ip_dext C (G := G) hG, e1, h]
  refine congrArg₂ (· * ·) (by norm_num [Nat.factorial]) (sum_congr rfl fun w _ => ?_)
  refine congrArg₂ (· * ·) rfl (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  refine congrArg₂ (· * ·) rfl (congrArg G (funext fun i => ?_))
  fin_cases i <;> rfl

end QGdS
#print axioms QGdS.wedgeA32
#print axioms QGdS.dextA4
#print axioms QGdS.adj3
#print axioms QGdS.ip_nc
