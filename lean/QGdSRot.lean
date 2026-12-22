import QGdSBasic
import Mathlib.Tactic.LinearCombination

/-! # Covariance: all equations hold in every orthonormal frame -/

namespace QGdS
open Finset

variable {n p q m : ℕ}

/-- Components of `A` in the frame `e'_a = ∑_b R a b e_b`. -/
noncomputable def rot (R : Fin n → Fin n → ℝ) (A : Ten n q) : Ten n q :=
  fun v => ∑ w : Fin q → Fin n, (∏ i, R (v i) (w i)) * A w

/-- `R` is orthogonal. -/
structure Orth (R : Fin n → Fin n → ℝ) : Prop where
  col : ∀ b c, ∑ a, R a b * R a c = if b = c then 1 else 0
  row : ∀ a b, ∑ c, R a c * R b c = if a = b then 1 else 0

variable {R : Fin n → Fin n → ℝ}

theorem Orth.symm (hR : Orth R) : Orth (fun a b => R b a) := ⟨hR.row, hR.col⟩

theorem Orth.parseval (hR : Orth R) (g h : Fin n → ℝ) :
    ∑ a, (∑ b, R a b * g b) * (∑ c, R a c * h c) = ∑ b, g b * h b := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  have : ∀ c, ∑ a, R a b * g b * (R a c * h c) = (if b = c then 1 else 0) * (g b * h c) := by
    intro c; rw [← hR.col, sum_mul]; exact sum_congr rfl fun a _ => by ring
  simp [this]

theorem rot_cons (A : Ten n (q + 1)) (a) (u : Fin q → Fin n) :
    rot R A (Fin.cons a u) = ∑ b, R a b * rot R (fun w => A (Fin.cons b w)) u := by
  unfold rot; rw [sum_cons]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_succ]; simp [mul_assoc]

theorem rot_perm (A : Ten n q) (v : Fin q → Fin n) (σ : Equiv.Perm (Fin q)) :
    rot R A (v ∘ σ) = rot R (fun w => A (w ∘ σ)) v := by
  unfold rot
  refine (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun w => ?_).symm
  have : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) w = w ∘ σ := by ext; simp
  rw [this]; congr 1
  exact (Equiv.prod_comp σ (fun i => R (v i) (w i))).symm

theorem rot_mul (c : ℝ) (T : Ten n q) (v) : rot R (fun w => c * T w) v = c * rot R T v := by
  unfold rot; rw [mul_sum]; exact sum_congr rfl fun w _ => by ring

theorem rot_sum {ι : Type*} (s : Finset ι) (T : ι → Ten n q) (v) :
    rot R (fun w => ∑ i ∈ s, T i w) v = ∑ i ∈ s, rot R (T i) v := by
  unfold rot; simp_rw [mul_sum]; exact sum_comm

theorem rot_sub {A B C : Ten n q} (h : ∀ v, A v - B v = C v) (v) :
    rot R A v - rot R B v = rot R C v := by
  unfold rot; rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by rw [← h]; ring

theorem rot_zero (v) : rot R (0 : Ten n q) v = 0 := by simp [rot]

theorem rot_inv (hR : Orth R) (A : Ten n q) (v) : rot (fun a b => R b a) (rot R A) v = A v := by
  induction q with
  | zero =>
    have : ∀ w, A w = A v := fun w => congrArg A (Subsingleton.elim _ _)
    simp [rot, this]
  | succ q ih =>
    rw [← Fin.cons_self_tail v, rot_cons]
    simp_rw [rot_cons A]
    have h1 : ∀ b, rot (fun a b => R b a)
        (fun w => ∑ c, R b c * rot R (fun w => A (Fin.cons c w)) w) (Fin.tail v)
        = ∑ c, R b c * A (Fin.cons c (Fin.tail v)) := by
      intro b
      rw [rot_sum univ (fun c w => R b c * rot R (fun w => A (Fin.cons c w)) w)]
      exact sum_congr rfl fun c _ => by rw [rot_mul, ih]
    simp_rw [h1, mul_sum]
    rw [sum_comm]
    have : ∀ c, ∑ b, R b (v 0) * (R b c * A (Fin.cons c (Fin.tail v)))
        = (if v 0 = c then 1 else 0) * A (Fin.cons c (Fin.tail v)) := by
      intro c; rw [← hR.col, sum_mul]; exact sum_congr rfl fun a _ => by ring
    simp [this]

theorem asym_rot (T : Ten n q) (v) : asym (rot R T) v = rot R (asym T) v := by
  unfold asym
  simp_rw [rot_perm]
  rw [rot_sum univ (fun (σ : Equiv.Perm (Fin q)) w => sg σ * T (w ∘ σ))]
  exact sum_congr rfl fun σ _ => (rot_mul _ _ _).symm

theorem Alt.rot {A : Ten n q} (hA : Alt A) : Alt (rot R A) := by
  intro v σ; rw [rot_perm, ← rot_mul]; congr 1; funext w; exact hA w σ

theorem sum_append (g : (Fin p → Fin n) → (Fin q → Fin n) → ℝ) :
    ∑ w : Fin (p + q) → Fin n, g (w ∘ Fin.castAdd q) (w ∘ Fin.natAdd p) = ∑ x, ∑ y, g x y := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun w => (w ∘ Fin.castAdd q, w ∘ Fin.natAdd p)
      invFun := fun x => Fin.append x.1 x.2
      left_inv := fun w => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      right_inv := fun x => by ext i <;> simp } _ _ fun w => rfl

theorem rot_ten (A : Ten n p) (B : Ten n q) (v : Fin (p + q) → Fin n) :
    rot R A (v ∘ Fin.castAdd q) * rot R B (v ∘ Fin.natAdd p)
      = rot R (fun w => A (w ∘ Fin.castAdd q) * B (w ∘ Fin.natAdd p)) v := by
  unfold rot
  rw [sum_mul_sum, ← sum_append]
  refine sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_add]; simp only [Function.comp]; ring

theorem wedge_rot (A : Ten n p) (B : Ten n q) (v) :
    wedge (rot R A) (rot R B) v = rot R (wedge A B) v := by
  unfold wedge
  rw [rot_mul, ← asym_rot]; congr 2; funext w; exact rot_ten A B w

/-- Contraction over the first index. -/
noncomputable def con (A : Ten n (p + 1)) (B : Ten n (q + 1)) : Ten n (p + q) := fun w =>
  ∑ a, A (Fin.cons a (w ∘ Fin.castAdd q)) * B (Fin.cons a (w ∘ Fin.natAdd p))

theorem con_rot (hR : Orth R) (A : Ten n (p + 1)) (B : Ten n (q + 1)) (v) :
    con (rot R A) (rot R B) v = rot R (con A B) v := by
  unfold con
  simp_rw [rot_cons]
  rw [hR.parseval, rot_sum univ (fun a w => A (Fin.cons a (w ∘ Fin.castAdd q)) *
    B (Fin.cons a (w ∘ Fin.natAdd p)))]
  exact sum_congr rfl fun a _ => rot_ten _ _ _

/-- Structure constants as a tensor. -/
def ften (f : Fin n → Fin n → Fin n → ℝ) : Ten n 3 := fun v => f (v 0) (v 1) (v 2)

/-- Structure constants in the new frame. -/
noncomputable def rotf (R : Fin n → Fin n → ℝ) (f : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ :=
  rot R (ften f) ![a, b, c]

theorem ften_rotf (f : Fin n → Fin n → Fin n → ℝ) : ften (rotf R f) = rot R (ften f) := by
  funext v; unfold rotf
  have : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
  show rot R (ften f) ![v 0, v 1, v 2] = _
  rw [this]

theorem dext_eq (f : Fin n → Fin n → Fin n → ℝ) (A : Ten n (m + 1)) (v) :
    dext f A v = -(1 / (2 * (m.factorial : ℝ))) * asym (con (p := 2) (ften f) A) v := rfl

theorem dext_rot (hR : Orth R) (f : Fin n → Fin n → Fin n → ℝ) (A : Ten n (m + 1)) (v) :
    dext (rotf R f) (rot R A) v = rot R (dext f A) v := by
  have h : dext f A = fun v => -(1 / (2 * (m.factorial : ℝ))) *
    asym (con (p := 2) (ften f) A) v := rfl
  rw [dext_eq, h, rot_mul, ← asym_rot, ften_rotf]
  congr 2; funext w; exact con_rot hR _ _ w

theorem sum_rot (hR : Orth R) (A B : Ten n q) :
    ∑ v, rot R A v * rot R B v = ∑ v, A v * B v := by
  induction q with
  | zero => simp [rot]
  | succ q ih =>
    rw [sum_cons, sum_cons]
    simp_rw [rot_cons]
    rw [sum_comm]
    simp_rw [hR.parseval]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => ih _ _

theorem ip_rot (hR : Orth R) (A B : Ten n q) : ip (rot R A) (rot R B) = ip A B := by
  unfold ip; rw [sum_rot hR]

theorem nsq_rot (hR : Orth R) (A : Ten n q) : nsq (rot R A) = nsq A := ip_rot hR A A

/-- `R S Rᵀ`. -/
def conj (R S : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ := ∑ a, ∑ b, R x a * R y b * S a b

theorem cip_rot (hR : Orth R) (A B : Ten n (m + 1)) (x y) :
    cip (rot R A) (rot R B) x y = conj R (cip A B) x y := by
  unfold cip conj
  simp_rw [rot_cons, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have e : ∑ v, rot R (fun w => A (Fin.cons a w)) v * rot R (fun w => B (Fin.cons b w)) v
      = ∑ v, A (Fin.cons a v) * B (Fin.cons b v) := sum_rot hR _ _
  rw [← e, mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem conj_sum (s : Finset ℕ) (C : ℕ → Fin n → Fin n → ℝ) (x y) :
    conj R (fun x y => ∑ m ∈ s, C m x y) x y = ∑ m ∈ s, conj R (C m) x y := by
  unfold conj; simp_rw [mul_sum]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]

theorem conj_delta (hR : Orth R) (c : ℝ) (x y) :
    conj R (fun a b => if a = b then c else 0) x y = if x = y then c else 0 := by
  unfold conj
  have : ∑ a, R x a * R y a * c = if x = y then c else 0 := by
    rw [← sum_mul, hR.row]; split_ifs <;> simp
  rw [← this]; exact sum_congr rfl fun a _ => by simp

theorem ric_eq (f : Fin n → Fin n → Fin n → ℝ) (x y) :
    ric f x y = -cip (fun w => ften f (w ∘ Equiv.swap 0 1))
        (fun w => ften f (w ∘ (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)))) x y
      - cip (fun w => ften f (w ∘ Equiv.swap 0 1)) (fun w => ften f (w ∘ Equiv.swap 0 1)) x y
      + 1 / 2 * cip (ften f) (ften f) x y := by
  unfold ric cip
  simp only [sum_cons (q := 1), sum_cons (q := 0)]
  have e : ∀ a b c : Fin n, ∀ v : Fin 0 → Fin n,
      ften f ((Fin.cons a (Fin.cons b (Fin.cons c v))) ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 3)))
        = f b a c ∧
      ften f ((Fin.cons a (Fin.cons b (Fin.cons c v))) ∘
        (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3))) = f c a b ∧
      ften f (Fin.cons a (Fin.cons b (Fin.cons c v))) = f a b c := by
    intro a b c v; exact ⟨rfl, rfl, rfl⟩
  simp only [fun a b c v => (e a b c v).1, fun a b c v => (e a b c v).2.1,
    fun a b c v => (e a b c v).2.2]
  simp [Nat.factorial]
  ring

theorem conj_lin (S₁ S₂ S₃ : Fin n → Fin n → ℝ) (a b c : ℝ) (x y) :
    conj R (fun x y => a * S₁ x y + b * S₂ x y + c * S₃ x y) x y
      = a * conj R S₁ x y + b * conj R S₂ x y + c * conj R S₃ x y := by
  unfold conj; simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem ric_rot (hR : Orth R) (f : Fin n → Fin n → Fin n → ℝ) (x y) :
    ric (rotf R f) x y = conj R (ric f) x y := by
  have h : ric f = fun x y => (-1) * cip (fun w => ften f (w ∘ Equiv.swap 0 1))
        (fun w => ften f (w ∘ (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)))) x y
      + (-1) * cip (fun w => ften f (w ∘ Equiv.swap 0 1)) (fun w => ften f (w ∘ Equiv.swap 0 1)) x y
      + 1 / 2 * cip (ften f) (ften f) x y := by
    funext x y; rw [ric_eq]; ring
  rw [h, conj_lin, ric_eq, ften_rotf]
  simp_rw [rot_perm]
  rw [cip_rot hR, cip_rot hR, cip_rot hR]; ring

/-- The equations with arbitrary source tensors: `S` in the Einstein equation, `J` in the Bianchi
identities, `T = ∑ t_I`, `U = ∑ (p_I - 3) t_I`. -/
structure Eqs (f : Fin n → Fin n → Fin n → ℝ) (H : Ten n 3) (F : (q : ℕ) → Ten n q)
    (S : Fin n → Fin n → ℝ) (J : (k : ℕ) → Ten n k) (Λ T U : ℝ) : Prop where
  anti : ∀ a b c, f a b c = -f a c b
  jac : ∀ e a b c, ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) = 0
  unim : ∀ b, ∑ a, f a a b = 0
  altH : Alt H
  altF : ∀ q, Alt (F q)
  L1 : 4 * Λ = T - ∑ q ∈ range 7, nsq (F q)
  L2 : 0 = U + 2 * nsq H - ∑ q ∈ range 7, (5 - (q : ℝ)) * nsq (F q)
  ein : ∀ x y, ric f x y = 1 / 2 * cip H H x y
    + 1 / 2 * ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x y
    + 1 / 2 * S x y + if x = y then -(1 / 4 * (T + ∑ q ∈ range 7, nsq (F q))) else 0
  bi1 : ∀ v, dext f (F 1) v = J 2 v
  bi2 : ∀ v, dext f (F 2) v - wedge H (F 0) v = J 3 v
  bi3 : ∀ v, dext f (F 3) v - wedge H (F 1) v = J 4 v
  bi4 : ∀ v, dext f (F 4) v - wedge H (F 2) v = J 5 v
  bi5 : ∀ v, dext f (F 5) v - wedge H (F 3) v = J 6 v
  dH : ∀ v, dext f H v = 0
  fluxB : ∀ B : Ten n 2, Alt B →
    ip (dext f B) H + ∑ q ∈ range 5, ip (wedge B (F q)) (F (2 + q)) = 0
  fluxC0 : ip H (F 3) = 0
  fluxC : ∀ m (C : Ten n (m + 1)), Alt C →
    ip (dext f C) (F (2 + m)) - ip (wedge H C) (F (3 + (m + 1))) = 0

variable {f : Fin n → Fin n → Fin n → ℝ} {H : Ten n 3} {F : (q : ℕ) → Ten n q}
  {S : Fin n → Fin n → ℝ} {J : (k : ℕ) → Ten n k} {Λ T U : ℝ}

theorem Config.IsSolution.eqs {D : Config n} (hD : D.IsSolution) :
    Eqs D.f D.H D.F (fun x y => if x = y then ∑ I, (if x ∈ I then D.t I else 0) else 0) D.src
      D.Λ (∑ I, D.t I) (∑ I, (6 - ((Iᶜ).card : ℝ)) * D.t I) where
  anti := hD.anti
  jac := hD.jac
  unim := hD.unim
  altH := hD.altH
  altF := hD.altF
  L1 := hD.L1
  L2 := hD.L2
  ein := fun x y => by
    rw [hD.ein x y]; unfold Config.F2; split_ifs <;> ring
  bi1 := hD.bi1
  bi2 := hD.bi2
  bi3 := hD.bi3
  bi4 := hD.bi4
  bi5 := hD.bi5
  dH := hD.dH
  fluxB := hD.fluxB
  fluxC0 := hD.fluxC0
  fluxC := hD.fluxC

theorem jac_con (f : Fin n → Fin n → Fin n → ℝ) (e a b c : Fin n) :
    con (p := 2) (q := 2) (ften f) (fun w => ften f (w ∘ Equiv.swap 0 1)) ![a, b, e, c]
      = ∑ u, f u a b * f e u c := rfl

/-- **Covariance.** The equations hold in every orthonormal frame. -/
theorem Eqs.rotate (h : Eqs f H F S J Λ T U) (hR : Orth R) :
    Eqs (rotf R f) (rot R H) (fun q => rot R (F q)) (conj R S) (fun k => rot R (J k)) Λ T U where
  anti := fun a b c => by
    unfold rotf
    have e : ![a, b, c] = ![a, c, b] ∘ Equiv.swap 1 2 := by funext i; fin_cases i <;> rfl
    rw [e, rot_perm, ← neg_one_mul, ← rot_mul]
    congr 1; funext w
    show f (w 0) (w 2) (w 1) = -1 * f (w 0) (w 1) (w 2)
    rw [h.anti]; ring
  jac := fun e a b c => by
    have key : ∀ a b c, ∑ u, rotf R f u a b * rotf R f e u c
        = rot R (con (p := 2) (q := 2) (ften f) (fun w => ften f (w ∘ Equiv.swap 0 1)))
          ![a, b, e, c] := by
      intro a b c
      rw [← con_rot hR, ← jac_con, ften_rotf]
      congr 1; funext w; exact rot_perm _ _ _
    simp only [sum_add_distrib, key]
    have e1 : ![b, c, e, a] = ![a, b, e, c] ∘ (Equiv.swap 0 1 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) := by
      funext i; fin_cases i <;> rfl
    have e2 : ![c, a, e, b] = ![a, b, e, c] ∘ (Equiv.swap 0 3 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2, rot_perm, rot_perm]
    unfold rot
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun w _ => ?_
    have := h.jac (w 2) (w 0) (w 1) (w 3)
    simp only [sum_add_distrib] at this
    rw [← mul_add, ← mul_add]
    refine mul_eq_zero_of_right _ (Eq.trans ?_ this)
    rfl
  unim := fun b => by
    unfold rotf
    have : ∀ a, rot R (ften f) ![a, a, b] = ∑ x, R a x * ∑ y, R a y *
        rot R (fun w : Fin 1 → Fin n => ften f (Fin.cons x (Fin.cons y w))) ![b] := by
      intro a
      rw [show ![a, a, b] = Fin.cons a (Fin.cons a ![b]) from rfl, rot_cons]
      exact sum_congr rfl fun x _ => by rw [rot_cons]
    simp_rw [this, mul_sum]
    rw [sum_comm]
    have h2 : ∀ x, ∑ a, ∑ y, R a x * (R a y *
        rot R (fun w : Fin 1 → Fin n => ften f (Fin.cons x (Fin.cons y w))) ![b])
        = rot R (fun w : Fin 1 → Fin n => ften f (Fin.cons x (Fin.cons x w))) ![b] := by
      intro x
      rw [sum_comm]
      have : ∀ y, ∑ a, R a x * (R a y *
          rot R (fun w : Fin 1 → Fin n => ften f (Fin.cons x (Fin.cons y w))) ![b])
          = (if x = y then 1 else 0) *
          rot R (fun w : Fin 1 → Fin n => ften f (Fin.cons x (Fin.cons y w))) ![b] := by
        intro y; rw [← hR.col, sum_mul]; exact sum_congr rfl fun a _ => by ring
      simp [this]
    simp_rw [h2]
    rw [← rot_sum univ (fun x (w : Fin 1 → Fin n) => ften f (Fin.cons x (Fin.cons x w)))]
    have h3 : (fun w : Fin 1 → Fin n => ∑ x, ften f (Fin.cons x (Fin.cons x w))) = 0 := by
      funext w; exact h.unim (w 0)
    rw [h3, rot_zero]
  altH := h.altH.rot
  altF := fun q => (h.altF q).rot
  L1 := by simpa only [nsq_rot hR] using h.L1
  L2 := by simpa only [nsq_rot hR] using h.L2
  ein := fun x y => by
    have h' : ric f = fun x y => 1 * (1 / 2 * cip H H x y
        + 1 / 2 * ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x y) + 1 / 2 * S x y + 1 *
        (if x = y then -(1 / 4 * (T + ∑ q ∈ range 7, nsq (F q))) else 0) := by
      funext x y; rw [h.ein]; ring
    have h2 : (fun x y => 1 / 2 * cip H H x y
        + 1 / 2 * ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x y) = fun x y =>
        1 / 2 * cip H H x y + 1 / 2 * (∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x y) + 0 * (0:ℝ) := by
      funext x y; ring
    have h3 : conj R (fun x y => ∑ m ∈ range 6, cip (F (m + 1)) (F (m + 1)) x y) x y
        = ∑ m ∈ range 6, cip (rot R (F (m + 1))) (rot R (F (m + 1))) x y := by
      simp_rw [cip_rot hR]
      exact conj_sum (range 6) (fun m => cip (F (m + 1)) (F (m + 1))) x y
    rw [ric_rot hR, h', conj_lin, conj_delta hR, h2,
      conj_lin (S₃ := fun _ _ => 0), h3, ← cip_rot hR]
    simp only [nsq_rot hR]; ring
  bi1 := fun v => by
    rw [dext_rot hR, show dext f (F 1) = J 2 from funext h.bi1]
  bi2 := fun v => by rw [dext_rot hR, wedge_rot]; exact rot_sub (q := 3) h.bi2 v
  bi3 := fun v => by rw [dext_rot hR, wedge_rot]; exact rot_sub (q := 4) h.bi3 v
  bi4 := fun v => by rw [dext_rot hR, wedge_rot]; exact rot_sub (q := 5) h.bi4 v
  bi5 := fun v => by rw [dext_rot hR, wedge_rot]; exact rot_sub (q := 6) h.bi5 v
  dH := fun v => by
    rw [dext_rot hR, show dext f H = 0 from funext h.dH, rot_zero]
  fluxB := fun B hB => by
    have e : B = rot R (rot (fun a b => R b a) B) := by
      funext v; exact (rot_inv hR.symm B v).symm
    have := h.fluxB _ (hB.rot (R := fun a b => R b a))
    rw [← this]
    conv_lhs => rw [e]
    congr 1
    · rw [show dext (rotf R f) (rot R (rot (fun a b => R b a) B))
        = rot R (dext f (rot (fun a b => R b a) B)) from funext (dext_rot hR _ _), ip_rot hR]
    · refine sum_congr rfl fun q _ => ?_
      rw [show wedge (rot R (rot (fun a b => R b a) B)) (rot R (F q))
        = rot R (wedge (rot (fun a b => R b a) B) (F q)) from funext (wedge_rot _ _), ip_rot hR]
  fluxC0 := by rw [ip_rot hR]; exact h.fluxC0
  fluxC := fun m C hC => by
    have e : C = rot R (rot (fun a b => R b a) C) := by
      funext v; exact (rot_inv hR.symm C v).symm
    have := h.fluxC m _ (hC.rot (R := fun a b => R b a))
    rw [← this]
    conv_lhs => rw [e]
    rw [show dext (rotf R f) (rot R (rot (fun a b => R b a) C))
        = rot R (dext f (rot (fun a b => R b a) C)) from funext (dext_rot hR _ _), ip_rot hR,
      show wedge (rot R H) (rot R (rot (fun a b => R b a) C))
        = rot R (wedge H (rot (fun a b => R b a) C)) from funext (wedge_rot _ _), ip_rot hR]

/-- Parity is preserved if `R` maps the directions along the planes to such directions. -/
theorem rot_par {I I' : Finset (Fin n)} {s : ℕ} (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0)
    {A : Ten n q} (hA : ∀ v, Odd (legs I v + s) → A v = 0) (v) (hv : Odd (legs I' v + s)) :
    rot R A v = 0 := by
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

end QGdS
