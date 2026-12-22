import QGdSDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Elementary facts on forms with constant components -/

namespace QGdS
open Finset

variable {n p q m : ℕ}

theorem sg_mul_self (σ : Equiv.Perm (Fin q)) : sg σ * sg σ = 1 := by
  unfold sg; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem asym_alt {A : Ten n q} (hA : Alt A) (v) : asym A v = q.factorial * A v := by
  unfold asym
  simp_rw [hA v, ← mul_assoc, sg_mul_self, one_mul]
  simp [Finset.card_univ, Fintype.card_perm]

theorem sum_cons (g : (Fin (q + 1) → Fin n) → ℝ) :
    ∑ v, g v = ∑ a, ∑ v : Fin q → Fin n, g (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type]; rfl

theorem nsq_nonneg (A : Ten n q) : 0 ≤ nsq A :=
  mul_nonneg (by positivity) (sum_nonneg fun v _ => mul_self_nonneg _)

theorem cip_self_nonneg (A : Ten n (m + 1)) (x) : 0 ≤ cip A A x x :=
  mul_nonneg (by positivity) (sum_nonneg fun v _ => mul_self_nonneg _)

@[simp] theorem nsq_zero : nsq (0 : Ten n q) = 0 := by simp [nsq, ip]
@[simp] theorem cip_zero (x y) : cip (0 : Ten n (m + 1)) 0 x y = 0 := by simp [cip]
@[simp] theorem dext_zero (f : Fin n → Fin n → Fin n → ℝ) : dext f (0 : Ten n (m + 1)) = 0 := by
  funext v; simp [dext, asym]
theorem dext_f0 (A : Ten n (m + 1)) : dext (fun _ _ _ => 0) A = 0 := by
  funext v; simp [dext, asym]
@[simp] theorem wedge_zero (A : Ten n p) : wedge A (0 : Ten n q) = 0 := by
  funext v; simp [wedge, asym]

/-- `∑_x |ι_x A|² = q |A|²`. -/
theorem sum_cip (A : Ten n (m + 1)) : ∑ x, cip A A x x = (m + 1) * nsq A := by
  unfold cip nsq ip
  rw [sum_cons, ← mul_sum, ← mul_assoc]
  congr 1
  rw [Nat.factorial_succ]; push_cast; field_simp

/-! Expansion of norms and contractions. -/

theorem nsq0 (A : Ten n 0) (v) : nsq A = A v ^ 2 := by
  have : ∀ w, A w = A v := fun w => congrArg A (Subsingleton.elim _ _)
  simp [nsq, ip, this, sq]

theorem nsq1 (A : Ten n 1) : nsq A = ∑ a, A ![a] ^ 2 := by
  unfold nsq ip; rw [sum_cons]
  simp [sq]; rfl

theorem nsq2 (A : Ten n 2) : nsq A = 1 / 2 * ∑ a, ∑ b, A ![a, b] ^ 2 := by
  unfold nsq ip; simp only [sum_cons (q := 1), sum_cons (q := 0)]
  simp [sq]; rfl

theorem nsq3 (A : Ten n 3) : nsq A = 1 / 6 * ∑ a, ∑ b, ∑ c, A ![a, b, c] ^ 2 := by
  unfold nsq ip; simp only [sum_cons (q := 2), sum_cons (q := 1), sum_cons (q := 0)]
  simp [sq, Nat.factorial]; rfl

theorem cip1 (A : Ten n 1) (x y) : cip A A x y = A ![x] * A ![y] := by
  unfold cip; simp; rfl

theorem cip2 (A : Ten n 2) (x y) : cip A A x y = ∑ a, A ![x, a] * A ![y, a] := by
  unfold cip; simp only [sum_cons (q := 0)]; simp; rfl

theorem cip3 (A : Ten n 3) (x y) :
    cip A A x y = 1 / 2 * ∑ a, ∑ b, A ![x, a, b] * A ![y, a, b] := by
  unfold cip; simp only [sum_cons (q := 1), sum_cons (q := 0)]; simp; rfl

/-! Low-degree antisymmetry. -/

theorem Alt.swap {A : Ten n q} (hA : Alt A) (v) {i j : Fin q} (h : i ≠ j) :
    A (v ∘ Equiv.swap i j) = -A v := by
  rw [hA, sg, Equiv.Perm.sign_swap h]; simp

theorem Alt.eq_zero {A : Ten n q} (hA : Alt A) {v} {i j : Fin q} (h : i ≠ j) (e : v i = v j) :
    A v = 0 := by
  have h1 := hA.swap v h
  have : v ∘ Equiv.swap i j = v := by
    funext k; simp only [Function.comp, Equiv.swap_apply_def]; split_ifs with a b <;> simp_all
  rw [this] at h1; linarith

theorem Alt.two {A : Ten n 2} (hA : Alt A) (a b) : A ![a, b] = -A ![b, a] := by
  rw [← hA.swap ![b, a] (i := 0) (j := 1) (by decide)]
  congr 1; funext k; fin_cases k <;> rfl

theorem Alt.three {A : Ten n 3} (hA : Alt A) (a b c) :
    A ![a, b, c] = -A ![b, a, c] ∧ A ![a, b, c] = -A ![a, c, b] := by
  constructor
  · rw [← hA.swap ![b, a, c] (i := 0) (j := 1) (by decide)]
    congr 1; funext k; fin_cases k <;> rfl
  · rw [← hA.swap ![a, c, b] (i := 1) (j := 2) (by decide)]
    congr 1; funext k; fin_cases k <;> rfl

/-- A form of degree larger than `n` vanishes. -/
theorem Alt.eq_zero_of_lt {A : Ten n q} (hA : Alt A) (h : n < q) : A = 0 := by
  funext v
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simpa using h)
  exact hA.eq_zero hij e

/-! `|A ∧ B| ≤ |A| |B|` for a single component. -/

theorem sum_perm_le (g : Ten n p) (hg : ∀ u, 0 ≤ g u) {v : Fin (p + q) → Fin n}
    (hv : Function.Injective v) (ι : Fin p → Fin (p + q)) (κ : Fin q → Fin (p + q))
    (hι : ∀ x, (∃ i, ι i = x) ∨ ∃ j, κ j = x) (hd : ∀ i j, ι i ≠ κ j) (hκ : Function.Injective κ)
    (hi : Function.Injective ι) :
    ∑ σ : Equiv.Perm (Fin (p + q)), g (v ∘ σ ∘ ι) ≤ q.factorial * ∑ u, g u := by
  classical
  rw [← sum_fiberwise univ (fun σ : Equiv.Perm (Fin (p + q)) => v ∘ σ ∘ ι), mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [sum_congr rfl (g := fun _ => g u) (fun σ hσ => by rw [(mem_filter.1 hσ).2]), sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg u)
  norm_cast
  by_cases hne : (univ.filter fun σ : Equiv.Perm (Fin (p + q)) => v ∘ σ ∘ ι = u).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  obtain ⟨σ₀, hσ₀⟩ := hne
  have e₀ := (mem_filter.1 hσ₀).2
  let R := {x : Fin (p + q) // ∀ i, x ≠ σ₀ (ι i)}
  have key : ∀ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (p + q)) => v ∘ σ ∘ ι = u),
      ∀ i, σ (ι i) = σ₀ (ι i) := by
    intro σ hσ i
    exact hv (congrFun ((mem_filter.1 hσ).2.trans e₀.symm) i)
  have cR : Fintype.card R = q := by
    have h1 := Fintype.card_subtype_compl (fun x => ∃ i, σ₀ (ι i) = x)
    have h2 : Fintype.card {x // ∃ i, σ₀ (ι i) = x} = p := by
      have : Function.Injective (fun i => σ₀ (ι i)) := σ₀.injective.comp hi
      have e : Fin p ≃ {x // ∃ i, σ₀ (ι i) = x} := Equiv.ofInjective _ this
      rw [← Fintype.card_congr e, Fintype.card_fin]
    rw [h2] at h1
    have h3 : Fintype.card R = Fintype.card {x // ¬ ∃ i, σ₀ (ι i) = x} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x =>
        ⟨fun h ⟨i, e⟩ => h i e.symm, fun h i e => h ⟨i, e.symm⟩⟩)
    rw [h3, h1]; simp
  have hc : Fintype.card (Fin q ↪ R) = q.factorial := by
    rw [Fintype.card_embedding_eq, cR, Fintype.card_fin, Nat.descFactorial_self]
  rw [← hc, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun σ => ⟨fun j => ⟨σ.1 (κ j), fun i h => ?_⟩, ?_⟩) ?_
  · rw [← key σ.1 σ.2 i] at h; exact hd i j (σ.1.injective h).symm
  · intro a b h; exact hκ (σ.1.injective (congrArg Subtype.val h))
  · intro σ τ h
    apply Subtype.ext; ext x
    rcases hι x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [key σ.1 σ.2, key τ.1 τ.2]
    · have := congrArg (fun e : Fin q ↪ R => ((e j : R) : Fin (p + q))) h
      exact congrArg Fin.val this

/-- One component of a wedge product is at most the product of the norms. -/
theorem wedge_sq_le (A : Ten n p) (B : Ten n q) {v : Fin (p + q) → Fin n}
    (hv : Function.Injective v) : wedge A B v ^ 2 ≤ nsq A * nsq B := by
  have hc : ∀ x : Fin (p + q), (∃ i, Fin.castAdd q i = x) ∨ ∃ j, Fin.natAdd p j = x := by
    intro x; refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) x
  have hd : ∀ (i : Fin p) (j : Fin q), Fin.castAdd q i ≠ Fin.natAdd p j := by
    intro i j h; have := congrArg Fin.val h; simp at this; omega
  have h1 := sum_perm_le (fun u => A u ^ 2) (fun u => sq_nonneg _) hv (Fin.castAdd q)
    (Fin.natAdd p) hc hd (Fin.natAdd_injective q p) (Fin.castAdd_injective p q)
  have h2 : ∑ σ : Equiv.Perm (Fin (p + q)), B (v ∘ σ ∘ Fin.natAdd p) ^ 2
      ≤ p.factorial * ∑ u, B u ^ 2 := by
    classical
    have hv' : Function.Injective (v ∘ (finAddFlip (m := p) (n := q)).symm) :=
      hv.comp (Equiv.injective _)
    have := sum_perm_le (n := n) (p := q) (q := p) (fun u => B u ^ 2) (fun u => sq_nonneg _) hv'
      (Fin.castAdd p) (Fin.natAdd q)
      (by intro x; refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) x)
      (by intro i j h; have := congrArg Fin.val h; simp at this; omega)
      (Fin.natAdd_injective p q) (Fin.castAdd_injective q p)
    refine le_trans (le_of_eq ?_) this
    refine Fintype.sum_equiv (Equiv.permCongr (finAddFlip (m := p) (n := q))) _ _ fun σ => ?_
    congr 2; funext i
    have : (finAddFlip (m := p) (n := q)).symm (Fin.castAdd p i) = Fin.natAdd p i := by
      rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]
    simp [Equiv.permCongr_apply, Function.comp, this]
  have cs := sum_mul_sq_le_sq_mul_sq univ
    (fun σ : Equiv.Perm (Fin (p + q)) => sg σ * A (v ∘ σ ∘ Fin.castAdd q))
    (fun σ => B (v ∘ σ ∘ Fin.natAdd p))
  have e1 : ∀ σ : Equiv.Perm (Fin (p + q)), (sg σ * A (v ∘ σ ∘ Fin.castAdd q)) ^ 2
      = A (v ∘ σ ∘ Fin.castAdd q) ^ 2 := fun σ => by
    rw [mul_pow, sq (sg σ), sg_mul_self, one_mul]
  simp only [e1] at cs
  have hp : (0 : ℝ) < p.factorial := by positivity
  have hq : (0 : ℝ) < q.factorial := by positivity
  have h3 : asym (fun w => A (w ∘ Fin.castAdd q) * B (w ∘ Fin.natAdd p)) v ^ 2
      ≤ (q.factorial * ∑ u, A u ^ 2) * (p.factorial * ∑ u, B u ^ 2) := by
    refine le_trans (le_of_eq ?_) (cs.trans (mul_le_mul h1 h2
      (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hq.le (sum_nonneg fun _ _ => sq_nonneg _))))
    unfold asym; congr 1
    exact sum_congr rfl fun σ _ => by simp only [Function.comp_assoc, mul_assoc]
  unfold wedge nsq ip
  simp only [← sq]
  rw [mul_pow]
  calc _ ≤ (1 / ((p.factorial : ℝ) * q.factorial)) ^ 2 *
        ((q.factorial * ∑ u, A u ^ 2) * (p.factorial * ∑ u, B u ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by field_simp

/-! Sources. -/

theorem perpVol_self (I : Finset (Fin n)) {k} (h : (Iᶜ).card = k) :
    perpVol I k ((Iᶜ).orderEmbOfFin h) = 1 := by
  unfold perpVol; rw [dif_pos h, ← Matrix.det_one (n := Fin k)]
  congr 1; ext i j; simp [Matrix.one_apply]

theorem perpVol_ne {I J : Finset (Fin n)} (hne : I ≠ J) {k} (h : (Iᶜ).card = k) :
    perpVol J k ((Iᶜ).orderEmbOfFin h) = 0 := by
  unfold perpVol
  split_ifs with hJ
  · have : ¬ Jᶜ ⊆ Iᶜ := fun hs => hne (compl_injective (eq_of_subset_of_card_le hs (by omega)).symm)
    obtain ⟨x, hx, hx'⟩ := not_subset.1 this
    have : x ∈ Set.range ((Jᶜ).orderEmbOfFin hJ) := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    refine Matrix.det_eq_zero_of_row_eq_zero i fun l => ?_
    simp only [Matrix.of_apply]
    rw [if_neg]; intro e; exact hx' (e ▸ orderEmbOfFin_mem _ h l)
  · rfl

theorem src_at (D : Config n) (I : Finset (Fin n)) {k} (h : (Iᶜ).card = k) :
    D.src k ((Iᶜ).orderEmbOfFin h) = D.ε I * D.t I := by
  unfold Config.src
  rw [sum_eq_single I, perpVol_self, mul_one]
  · intro J _ hJ; rw [perpVol_ne hJ.symm, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem legs_enum (I J : Finset (Fin n)) {k} (h : (Jᶜ).card = k) :
    legs I ((Jᶜ).orderEmbOfFin h) = (Jᶜ ∩ Iᶜ).card := by
  unfold legs
  have := sum_map univ ((Jᶜ).orderEmbOfFin h).toEmbedding (fun x => if x ∈ I then 0 else 1)
  rw [map_orderEmbOfFin_univ] at this
  rw [← filter_mem_eq_inter, card_filter]
  refine Eq.trans this.symm (sum_congr rfl fun x _ => ?_)
  by_cases h : x ∈ I <;> simp [h]

/-! Parity of forms under a reflection. -/

theorem legs_comp (I : Finset (Fin n)) (v : Fin q → Fin n) (σ : Equiv.Perm (Fin q)) :
    legs I (v ∘ σ) = legs I v :=
  Equiv.sum_comp σ (fun i => if v i ∈ I then 0 else 1)

theorem legs_cons (I : Finset (Fin n)) (a) (v : Fin q → Fin n) :
    legs I (Fin.cons a v : Fin (q + 1) → Fin n) = (if a ∈ I then 0 else 1) + legs I v := by
  unfold legs; rw [Fin.sum_univ_succ]; simp

theorem legs_add (I : Finset (Fin n)) (v : Fin (p + q) → Fin n) :
    legs I v = legs I (v ∘ Fin.castAdd q) + legs I (v ∘ Fin.natAdd p) := by
  unfold legs; rw [Fin.sum_univ_add]; rfl

theorem asym_par {I : Finset (Fin n)} {s : ℕ} {T : Ten n q}
    (hT : ∀ v, Odd (legs I v + s) → T v = 0) (v) (h : Odd (legs I v + s)) : asym T v = 0 := by
  unfold asym
  exact sum_eq_zero fun σ _ => by rw [hT _ (by rwa [legs_comp]), mul_zero]

theorem dext_par {I : Finset (Fin n)} {s : ℕ} {f : Fin n → Fin n → Fin n → ℝ}
    (hf : ∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0) {A : Ten n (m + 1)}
    (hA : ∀ v, Odd (legs I v + s) → A v = 0) (v) (h : Odd (legs I v + s)) : dext f A v = 0 := by
  unfold dext
  rw [asym_par (s := s) _ v h, mul_zero]
  intro w hw
  refine sum_eq_zero fun a _ => ?_
  by_cases h1 : Odd (legs I ![a, w (Fin.castAdd m 0), w (Fin.castAdd m 1)])
  · rw [hf _ _ _ h1, zero_mul]
  · rw [hA, mul_zero]
    rw [legs_cons]
    rw [legs_add] at hw
    have e : legs I (w ∘ Fin.castAdd m) =
        (if w (Fin.castAdd m 0) ∈ I then 0 else 1) + (if w (Fin.castAdd m 1) ∈ I then 0 else 1) := by
      unfold legs; rw [Fin.sum_univ_two]; rfl
    have e' : legs I ![a, w (Fin.castAdd m 0), w (Fin.castAdd m 1)] = (if a ∈ I then 0 else 1) +
      ((if w (Fin.castAdd m 0) ∈ I then 0 else 1) + (if w (Fin.castAdd m 1) ∈ I then 0 else 1)) := by
      unfold legs; rw [Fin.sum_univ_three, add_assoc]; rfl
    rw [e'] at h1; rw [e] at hw
    rw [Nat.odd_iff] at *; omega

theorem wedge_par {I : Finset (Fin n)} {s s' : ℕ} {A : Ten n p} {B : Ten n q}
    (hA : ∀ v, Odd (legs I v + s) → A v = 0) (hB : ∀ v, Odd (legs I v + s') → B v = 0)
    (v) (h : Odd (legs I v + (s + s'))) : wedge A B v = 0 := by
  unfold wedge
  rw [asym_par (s := s + s') _ v h, mul_zero]
  intro w hw
  rw [legs_add] at hw
  by_cases h1 : Odd (legs I (w ∘ Fin.castAdd q) + s)
  · rw [hA _ h1, zero_mul]
  · rw [hB, mul_zero]; rw [Nat.odd_iff] at *; omega

end QGdS
