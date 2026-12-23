import QGdSDualD
import QGdSFiveB
import QGdSTorus

/-! # Type IIA, `d = 5`: plane rotations in `n` dimensions, covariance of the source terms, the system with
6-branes only, `d² = 0` on two-forms -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

section
variable {n q m : ℕ}

/-! ## Plane rotations -/

/-- Rotation in the plane `(e_i, e_j)`. -/
def gv (i j : Fin n) (c s : ℝ) : Fin n → Fin n → ℝ := fun a x =>
  if a = i then (if x = i then c else if x = j then s else 0)
  else if a = j then (if x = i then -s else if x = j then c else 0) else if a = x then 1 else 0

def mx (i j : Fin n) (c s : ℝ) (g : Fin n → ℝ) (a : Fin n) : ℝ :=
  if a = i then c * g i + s * g j else if a = j then -s * g i + c * g j else g a

theorem sum_gv {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (g : Fin n → ℝ) (a) :
    ∑ x, gv i j c s a x * g x = mx i j c s g a := by
  have key : ∀ p q : ℝ, ∑ x, (if x = i then p else if x = j then q else 0) * g x = p * g i + q * g j := by
    intro p q
    have : ∀ x, (if x = i then p else if x = j then q else 0) * g x
        = (if x = i then p * g i else 0) + (if x = j then q * g j else 0) := by
      intro x
      by_cases h1 : x = i
      · rw [if_pos h1, if_pos h1, if_neg (fun h => hij (h1.symm.trans h)), h1]; ring
      · by_cases h2 : x = j
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, h2]; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib]; simp
  unfold gv mx
  by_cases h1 : a = i
  · simp only [if_pos h1]; exact key c s
  · by_cases h2 : a = j
    · simp only [if_neg h1, if_pos h2]; exact key (-s) c
    · simp only [if_neg h1, if_neg h2]; simp

theorem gv_symm {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (a x) : gv i j c s a x = gv i j c (-s) x a := by
  unfold gv
  by_cases h1 : a = i <;> by_cases h2 : a = j <;> by_cases h3 : x = i <;> by_cases h4 : x = j <;>
    simp_all [eq_comm]

theorem gv_row {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (a b) :
    ∑ x, gv i j c s a x * gv i j c s b x = if a = b then 1 else 0 := by
  have hji := hij.symm
  rw [sum_gv hij]
  unfold mx gv
  by_cases h1 : a = i
  · subst h1
    by_cases h3 : b = a
    · subst h3; simp [hji]; linarith
    · by_cases h4 : b = j
      · subst h4; simp [hij, hji]; ring
      · simp [h3, h4, Ne.symm h3]
  · by_cases h2 : a = j
    · subst h2
      by_cases h3 : b = i
      · subst h3; simp [hij, hji]; ring
      · by_cases h4 : b = a
        · subst h4; simp [hij, hji]; linarith
        · simp [h3, h4, hij, hji, Ne.symm h4]
    · by_cases h3 : b = i
      · subst h3; simp [h1, h2]
      · by_cases h4 : b = j
        · subst h4; simp [h1, h2, hji]
        · simp [h1, h2, h3, h4, eq_comm]

theorem orth_gv {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : Orth (gv i j c s) := by
  refine ⟨fun b x => ?_, gv_row hij h⟩
  have := gv_row (c := c) (s := -s) hij (by rw [neg_sq]; exact h) b x
  rw [← this]
  exact sum_congr rfl fun a _ => by rw [gv_symm hij c s a b, gv_symm hij c s a x]

/-- A rotation in a plane that is inside `I` or outside `I` keeps the blocks. -/
theorem gv_block {i j : Fin n} {I : Finset (Fin n)} (hI : i ∈ I ↔ j ∈ I) (c z : ℝ) (a b) :
    (a ∈ I ↔ b ∈ I) ∨ gv i j c z a b = 0 := by
  by_cases ha : a = i
  · by_cases hb : b = i
    · left; rw [ha, hb]
    · by_cases hb' : b = j
      · left; rw [ha, hb']; exact hI
      · right; unfold gv; rw [if_pos ha, if_neg hb, if_neg hb']
  · by_cases ha' : a = j
    · by_cases hb : b = i
      · left; rw [ha', hb]; exact hI.symm
      · by_cases hb' : b = j
        · left; rw [ha', hb']
        · right; unfold gv; rw [if_neg ha, if_pos ha', if_neg hb, if_neg hb']
    · by_cases hab : a = b
      · left; rw [hab]
      · right; unfold gv; rw [if_neg ha, if_neg ha', if_neg hab]

theorem rot3n (R : Fin n → Fin n → ℝ) (A : Ten n 3) (a b c) :
    rot R A ![a, b, c] = ∑ x, R a x * ∑ y, R b y * ∑ z, R c z * A ![x, y, z] := by
  unfold rot
  simp only [sum_cons (q := 2), sum_cons (q := 1), sum_cons (q := 0), mul_sum]
  simp only [Fin.prod_univ_three, univ_unique, sum_singleton]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  show R a x * R b y * R c z * A ![x, y, z] = _
  ring

theorem rotf_gv {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (a b d) :
    rotf (gv i j c s) f a b d
    = mx i j c s (fun x => mx i j c s (fun y => mx i j c s (fun z => f x y z) d) b) a := by
  have : rotf (gv i j c s) f a b d = rot (gv i j c s) (ften f) ![a, b, d] := rfl
  rw [this, rot3n]; simp only [sum_gv hij]; rfl

/-! ## Covariance of source terms and leg counts -/

theorem conj_diag {R : Fin n → Fin n → ℝ} (hR : Orth R) {g g' : Fin n → ℝ} (h : ∀ a b, R a b = 0 ∨ g' a = g b)
    (x y) : conj R (fun a b => if a = b then g a else 0) x y = if x = y then g' x else 0 := by
  unfold conj
  have e : ∀ a, ∑ b, R x a * R y b * (if a = b then g a else 0) = g' x * (R x a * R y a) := by
    intro a
    rw [sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero]) (by simp), if_pos rfl]
    rcases h x a with h | h
    · rw [h]; ring
    · rw [h]; ring
  rw [sum_congr rfl fun a _ => e a, ← mul_sum, hR.row]; split_ifs <;> simp

theorem conj_fsum {ι : Type*} (s : Finset ι) (R : Fin n → Fin n → ℝ) (C : ι → Fin n → Fin n → ℝ) (x y) :
    conj R (fun x y => ∑ m ∈ s, C m x y) x y = ∑ m ∈ s, conj R (C m) x y := by
  unfold conj; simp_rw [mul_sum]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]

/-- The number of legs outside `I` is preserved by a block rotation. -/
theorem rot_legs {I I' : Finset (Fin n)} {R : Fin n → Fin n → ℝ} {k : ℕ} (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0)
    {A : Ten n q} (hA : ∀ v, legs I v ≠ k → A v = 0) (v) (hv : legs I' v ≠ k) : rot R A v = 0 := by
  unfold rot
  refine sum_eq_zero fun w _ => ?_
  by_cases h : ∀ i, (v i ∈ I' ↔ w i ∈ I)
  · rw [hA w, mul_zero]
    have : legs I w = legs I' v := by
      unfold legs; exact sum_congr rfl fun i _ => by simp only [h i]
    rwa [this]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : R (v i) (w i) = 0 := (hb _ _).resolve_left (by tauto)
    rw [prod_eq_zero (mem_univ i) this, zero_mul]

theorem nce {x y : Fin n} (hx : x ≠ y) {v : Fin m → Fin n} (h : ∀ i, v i ≠ y) :
    ∀ i, (Fin.cons x v : Fin (m + 1) → Fin n) i ≠ y := by
  intro i; refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using h j

/-! ## `d² = 0` on two-forms -/
variable {f : Fin n → Fin n → Fin n → ℝ}

theorem dd2 (an : ∀ a b c, f a b c = -f a c b)
    (hj : ∀ e a b c, ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) = 0)
    {A : Ten n 2} (hA : Alt A) (a b c e : Fin n) :
    dext f (dext f A : Ten n 3) ![a, b, c, e] = 0 := by
  have aT : Alt (dext f A : Ten n 3) := Alt.dext f A
  let Q : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l => ∑ u, ∑ w, f u i j * f w u k * A ![w, l]
  let W : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l => ∑ u, ∑ w, f u i j * f w k l * A ![w, u]
  have E : ∀ i j k l, ∑ u, f u i j * (dext f A : Ten n 3) ![u, k, l] = -(Q i j k l - Q i j l k + W i j k l) := by
    intro i j k l
    have h : ∀ u, f u i j * (dext f A : Ten n 3) ![u, k, l]
        = -∑ w, (f u i j * f w u k * A ![w, l] - f u i j * f w u l * A ![w, k] + f u i j * f w k l * A ![w, u]) := by
      intro u
      rw [show (dext f A : Ten n 3) ![u, k, l] = _ from dext_two an A u k l, mul_neg, mul_sum]
      congr 1; exact sum_congr rfl fun w _ => by rw [an w l u]; ring
    rw [sum_congr rfl fun u _ => h u, sum_neg_distrib]
    simp only [sum_add_distrib, sum_sub_distrib]; rfl
  have J3 : ∀ a b c l, Q a b c l - Q a c b l + Q b c a l = 0 := by
    intro a b c l
    have co : ∀ i j k, Q i j k l = ∑ w, (∑ u, f u i j * f w u k) * A ![w, l] := by
      intro i j k; show ∑ u, ∑ w, _ = _; rw [sum_comm]
      exact sum_congr rfl fun w _ => (sum_mul _ _ _).symm
    rw [co, co, co, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun w _ => ?_
    have h := hj w a b c
    simp only [sum_add_distrib] at h
    have h2 : ∑ u, f u a c * f w u b = -∑ u, f u c a * f w u b := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [an u a c]; ring
    rw [h2]; linear_combination A ![w, l] * h
  have S2 : ∀ i j k l, W i j k l + W k l i j = 0 := by
    intro i j k l
    have : W i j k l = -W k l i j := by
      show ∑ u, ∑ w, _ = -∑ u, ∑ w, _
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun u _ => by rw [hA.two w u]; ring
    rw [this]; ring
  refine Eq.trans (dext_three an aT a b c e) ?_
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [E, E, E, E, E, E]
  linear_combination J3 a b c e - J3 a b e c + J3 a c e b - J3 b c e a + S2 a b c e - S2 a c b e + S2 a e b c

/-- A product with a zero-form. -/
theorem wedge0 {A : Ten n 3} (hA : Alt A) (B : Ten n 0) (v : Fin 3 → Fin n) :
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
end

/-! ## The equations with 6-branes only -/

/-- Type IIA, `n = 5`, with sources only of dimension 6. -/
structure E6 (f : Fin 5 → Fin 5 → Fin 5 → ℝ) (H : Ten 5 3) (F : (q : ℕ) → Ten 5 q) (S : Fin 5 → Fin 5 → ℝ)
    (J : (q : ℕ) → Ten 5 q) (Λ T : ℝ) : Prop where
  E : Eqs f H F S J Λ T (3 * T)
  Fo : ∀ q, Odd q → F q = 0

namespace E6
variable {f : Fin 5 → Fin 5 → Fin 5 → ℝ} {H : Ten 5 3} {F : (q : ℕ) → Ten 5 q} {S : Fin 5 → Fin 5 → ℝ}
  {J : (q : ℕ) → Ten 5 q} {Λ T : ℝ} (s : E6 f H F S J Λ T)
include s

theorem rotate {R : Fin 5 → Fin 5 → ℝ} (hR : Orth R) :
    E6 (rotf R f) (rot R H) (fun q => rot R (F q)) (conj R S) (fun q => rot R (J q)) Λ T :=
  ⟨s.E.rotate hR, fun q hq => by funext v; show rot R (F q) v = 0; rw [s.Fo q hq, rot_zero]⟩

theorem F6 : F 6 = 0 := (s.E.altF 6).eq_zero_of_lt (by norm_num)

theorem nsum : ∑ q ∈ range 7, nsq (F q) = nsq (F 0) + nsq (F 2) + nsq (F 4) := by
  simp only [sum_range_succ, sum_range_zero, s.Fo 1 (by decide), s.Fo 3 (by decide), s.Fo 5 (by decide),
    s.F6, nsq_zero]
  ring

theorem traces : T = 4 * Λ + nsq (F 0) + nsq (F 2) + nsq (F 4) ∧ nsq (F 0) = 6 * Λ + nsq H + nsq (F 4) := by
  have h1 := s.E.L1; have h2 := s.E.L2
  rw [s.nsum] at h1
  simp only [sum_range_succ, sum_range_zero, s.Fo 1 (by decide), s.Fo 3 (by decide), s.Fo 5 (by decide),
    s.F6, nsq_zero] at h2
  push_cast at h2
  exact ⟨by linarith, by linarith⟩

/-- Einstein equations, with the traces used. -/
theorem ein (x) : ric f x x = 1 / 2 * cip H H x x + 1 / 2 * (cip (F 2) (F 2) x x + cip (F 4) (F 4) x x)
    + 1 / 2 * S x x - 1 / 2 * T + Λ := by
  rw [s.E.ein x x, s.nsum, if_pos rfl]
  have e : ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x x = cip (F 2) (F 2) x x + cip (F 4) (F 4) x x := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero]
    have a1 : cip (F (0 + 1)) (F (0 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (0 + 1) = 0 from s.Fo 1 (by decide)]; rfl
    have a3 : cip (F (2 + 1)) (F (2 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (2 + 1) = 0 from s.Fo 3 (by decide)]; rfl
    have a5 : cip (F (4 + 1)) (F (4 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (4 + 1) = 0 from s.Fo 5 (by decide)]; rfl
    have a6 : cip (F (5 + 1)) (F (5 + 1)) x x = 0 := cip_z _ _ fun u => by
      rw [show F (5 + 1) = 0 from s.F6]; rfl
    rw [a1, a3, a5, a6]
    show 0 + 0 + cip (F 2) (F 2) x x + 0 + cip (F 4) (F 4) x x + 0 + 0 = _
    ring
  rw [e]
  linarith [s.traces.1]

/-- The `H` equation in components. -/
theorem KB (i j) : -(1 / 2) * ∑ a, ∑ b, f i a b * H ![a, b, j] + 1 / 2 * (F 0 ![] * F 2 ![i, j])
      + 1 / 2 * ip (F 2) (i2 (F 4) i j)
    - (-(1 / 2) * ∑ a, ∑ b, f j a b * H ![a, b, i] + 1 / 2 * (F 0 ![] * F 2 ![j, i])
      + 1 / 2 * ip (F 2) (i2 (F 4) j i)) = 0 := by
  have h := asym_zero (fun w : Fin 2 → Fin 5 => -(1 / 2) * (∑ a, ∑ b, f (w 0) a b * H ![a, b, w 1])
    + 1 / 2 * (F 0 ![] * F 2 ![w 0, w 1]) + 1 / 2 * ip (F 2) (i2 (F 4) (w 0) (w 1)))
    (fun C hC => ?_) ![i, j]
  · rw [asym_two] at h; exact h
  have e := s.E.fluxB C hC
  simp only [sum_range_succ, sum_range_zero, s.Fo 1 (by decide), s.Fo 3 (by decide),
    wedge_zero, ip_zero_left] at e
  have a1 : ip (dext f C) H = _ := adj1 C s.E.altH
  have a2 : ip (wedge C (F 0)) (F (2 + 0)) = _ := ip_wedge_l C (F 0) (G := F 2) (s.E.altF 2)
  have a3 : ip (wedge C (F 2)) (F (2 + 2)) = _ := ip_wedge_l C (F 2) (G := F 4) (s.E.altF 4)
  have a4 : F (2 + 4) = 0 := s.F6
  have b2 : ∀ u : Fin 2 → Fin 5, ip (F 0) (fun w => F 2 (Fin.append u w : Fin (2 + 0) → Fin 5))
      = F 0 ![] * F 2 ![u 0, u 1] := by
    intro u
    have z : ∀ g : (Fin 0 → Fin 5) → ℝ, ∑ w, g w = g ![] := fun g =>
      Fintype.sum_eq_single ![] (fun w hw => absurd (Subsingleton.elim _ _) hw)
    unfold ip
    rw [z, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    refine congrArg₂ (· * ·) rfl (congrArg (F 2) (funext fun k => ?_))
    fin_cases k <;> rfl
  have b3 : ∀ u : Fin 2 → Fin 5, ip (F 2) (fun w => F 4 (Fin.append u w : Fin (2 + 2) → Fin 5))
      = ip (F 2) (i2 (F 4) (u 0) (u 1)) := by
    intro u; congr 1; funext w; refine congrArg (F 4) (funext fun k => ?_)
    fin_cases k <;> rfl
  simp only [b2] at a2; simp only [b3] at a3
  rw [a1, a2, a3, a4, ip_zero_right] at e
  rw [lin3]
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [f2] at e; linarith

/-- The current `J₃` of all 6-branes is closed. -/
theorem dJ3 (a b c e) : dext f (J 3) ![a, b, c, e] = 0 := by
  have h1 := dd2 s.E.anti s.E.jac (s.E.altF 2) a b c e
  have h2 := s.E.dH ![a, b, c, e]
  have aD : Alt (dext f (F 2) : Ten 5 3) := Alt.dext f (F 2)
  have k : ∀ u, J 3 u = (dext f (F 2) : Ten 5 3) u - H u * F 0 ![] := fun u => by
    rw [← wedge0 s.E.altH (F 0) u]; exact (s.E.bi2 u).symm
  have aJ : Alt (J 3) := by
    have : J 3 = fun v => (dext f (F 2) : Ten 5 3) v - H v * F 0 ![] := funext k
    rw [this]; exact alt_sub aD (fun v σ => by
      show H (v ∘ σ) * F 0 ![] = sg σ * (H v * F 0 ![]); rw [s.E.altH v σ]; ring)
  have h1' := (dext_three s.E.anti aD a b c e).symm.trans h1
  rw [dext_three s.E.anti s.E.altH] at h2
  refine Eq.trans (dext_three s.E.anti aJ a b c e) ?_
  simp only [k, sum_add_distrib, sum_sub_distrib, mul_sub, ← mul_assoc, ← sum_mul] at h1' h2 ⊢
  linear_combination h1' - F 0 ![] * h2

end E6
end QGdS
#print axioms QGdS.rotf_gv
#print axioms QGdS.dd2
#print axioms QGdS.E6.KB
#print axioms QGdS.E6.dJ3
