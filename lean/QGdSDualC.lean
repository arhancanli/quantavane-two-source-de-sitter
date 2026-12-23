import QGdSDualB

/-! # The T-dual of an O5 configuration along a central direction of the planes (`e_5`) is an O4 configuration:
the dual data, algebra, norms, Einstein equations -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

/-! ## Vectors with and without the entry 5 -/

theorem front5 {m : ℕ} {v : Fin (m + 1) → Fin 6} {i} (h : v i = 5) :
    ∃ u : Fin m → Fin 6, v ∘ Equiv.swap 0 i = Fin.cons 5 u := by
  refine ⟨Fin.tail (v ∘ Equiv.swap 0 i), ?_⟩
  have := Fin.cons_self_tail (v ∘ Equiv.swap 0 i)
  rw [← this]; simp [h]

theorem alt_zero5 {m : ℕ} {A : Ten 6 (m + 1)} (hA : Alt A) (h1 : ∀ v, (∀ i, v i ≠ 5) → A v = 0)
    (h2 : ∀ u, A (Fin.cons 5 u) = 0) (v) : A v = 0 := by
  by_cases h : ∃ i, v i = 5
  · obtain ⟨i, hi⟩ := h
    obtain ⟨u, hu⟩ := front5 hi
    have := hA v (Equiv.swap 0 i)
    rw [hu, h2] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · have := sg_mul_self (Equiv.swap 0 i); rw [h] at this; norm_num at this
    · exact h
  · push Not at h; exact h1 v h

theorem legs45 {q : ℕ} {v : Fin q → Fin 6} (h : ∀ i, v i ≠ 5) : legs {4} v = legs {4, 5} v := by
  unfold legs; refine sum_congr rfl fun i _ => ?_
  simp [h i]

theorem par5 {m k : ℕ} {A : Ten 6 (m + 1)} (hA : Alt A)
    (h1 : ∀ v, (∀ i, v i ≠ 5) → Odd (legs {4, 5} v + k) → A v = 0)
    (h2 : ∀ u : Fin m → Fin 6, (∀ i, u i ≠ 5) → Odd (legs {4, 5} u + 1 + k) → A (Fin.cons 5 u) = 0) (v)
    (hv : Odd (legs {4} v + k)) : A v = 0 := by
  by_cases h : ∃ i, v i = 5
  · obtain ⟨i, hi⟩ := h
    obtain ⟨u, hu⟩ := front5 hi
    have hs := hA v (Equiv.swap 0 i)
    have hl := legs_comp {4} v (Equiv.swap 0 i)
    rw [hu] at hs hl
    by_cases h5 : ∃ j, u j = 5
    · obtain ⟨j, hj⟩ := h5
      rw [hA.eq_zero (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm (by simp [hj])] at hs
      rcases mul_eq_zero.1 hs.symm with h | h
      · have := sg_mul_self (Equiv.swap 0 i); rw [h] at this; norm_num at this
      · exact h
    push Not at h5
    rw [h2 u h5 (by
      rw [legs_cons, if_neg (by decide), legs45 h5] at hl
      rw [← hl] at hv; rw [Nat.odd_iff] at hv ⊢; omega)] at hs
    rcases mul_eq_zero.1 hs.symm with h | h
    · have := sg_mul_self (Equiv.swap 0 i); rw [h] at this; norm_num at this
    · exact h
  · push Not at h; exact h1 v h (by rwa [← legs45 h])

theorem nc1 {a : Fin 6} (ha : a ≠ 5) : ∀ i, (![a] : Fin 1 → Fin 6) i ≠ 5 := by
  intro i; fin_cases i; exact ha
theorem nc2 {a b : Fin 6} (ha : a ≠ 5) (hb : b ≠ 5) : ∀ i, (![a, b] : Fin 2 → Fin 6) i ≠ 5 := by
  intro i; fin_cases i; exacts [ha, hb]
theorem nc3 {a b c : Fin 6} (ha : a ≠ 5) (hb : b ≠ 5) (hc : c ≠ 5) :
    ∀ i, (![a, b, c] : Fin 3 → Fin 6) i ≠ 5 := by
  intro i; fin_cases i; exacts [ha, hb, hc]
theorem nc4 {a b c d : Fin 6} (ha : a ≠ 5) (hb : b ≠ 5) (hc : c ≠ 5) (hd : d ≠ 5) :
    ∀ i, (![a, b, c, d] : Fin 4 → Fin 6) i ≠ 5 := by
  intro i; fin_cases i; exacts [ha, hb, hc, hd]
theorem ncc {m : ℕ} {x : Fin 6} (hx : x ≠ 5) {v : Fin m → Fin 6} (h : ∀ i, v i ≠ 5) :
    ∀ i, (Fin.cons x v : Fin (m + 1) → Fin 6) i ≠ 5 := by
  intro i; refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using h j

/-- Four-forms without legs along `e_4`, `e_5`. -/
theorem top4 {A : Ten 6 4} (hA : Alt A) (h : ∀ v, (∃ i, v i ∈ ({4, 5} : Finset (Fin 6))) → A v = 0) :
    nsq A = A ![0, 1, 2, 3] ^ 2 := by
  have key : ∀ x : Fin 6, x ≠ 4 → x ≠ 5 → ∀ v : Fin 4 → Fin 6, (∀ i, v i ≠ x) → A v = 0 := by
    intro x h4 h5 v hv
    by_contra h0
    have hi := hA.inj h0
    have hs : univ.image v ⊆ ({4, 5, x} : Finset (Fin 6))ᶜ := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.1 hy
      have : v i ∉ ({4, 5} : Finset (Fin 6)) := fun hm => h0 (h v ⟨i, hm⟩)
      simp only [mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this ⊢
      exact ⟨this.1, this.2, hv i⟩
    have hc := card_le_card hs
    rw [card_image_of_injective _ hi, card_compl, card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    have : ({4, 5, x} : Finset (Fin 6)).card = 3 := by
      revert h4 h5; clear * -; revert x; decide
    omega
  have a1 := hA.contract 0
  have a2 := a1.contract 1
  have a3 := a2.contract 2
  have e1 : nsq A = nsq (fun u : Fin 3 → Fin 6 => A (Fin.cons 0 u)) :=
    nsq_eq_cip hA 0 (key 0 (by decide) (by decide))
  have e2 : nsq (fun u : Fin 3 → Fin 6 => A (Fin.cons 0 u))
      = nsq (fun u : Fin 2 → Fin 6 => A (Fin.cons 0 (Fin.cons 1 u))) :=
    nsq_eq_cip a1 1 fun v hv => key 1 (by decide) (by decide) _ fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hv j
  have e3 : nsq (fun u : Fin 2 → Fin 6 => A (Fin.cons 0 (Fin.cons 1 u)))
      = nsq (fun u : Fin 1 → Fin 6 => A (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 u)))) :=
    nsq_eq_cip a2 2 fun v hv => key 2 (by decide) (by decide) _ fun i => by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · simp
      · simp
      · simpa using hv k
  have e4 : nsq (fun u : Fin 1 → Fin 6 => A (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 u))))
      = nsq (fun u : Fin 0 → Fin 6 => A (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 (Fin.cons 3 u))))) :=
    nsq_eq_cip a3 3 fun v hv => key 3 (by decide) (by decide) _ fun i => by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j) i
      · show (0 : Fin 6) ≠ 3; decide
      · show (1 : Fin 6) ≠ 3; decide
      · show (2 : Fin 6) ≠ 3; decide
      · show v l ≠ 3; exact hv l
  rw [e1, e2, e3, e4, nsq0 _ ![]]
  exact congrArg (fun w => A w ^ 2) (funext fun i => by fin_cases i <;> rfl)

/-- A five-form component without the entry 5 contains 4 exactly once. -/
theorem legs_nc5 {v : Fin 5 → Fin 6} (hv : Function.Injective v) (h : ∀ i, v i ≠ 5) : legs {4, 5} v = 4 := by
  have : ∀ i, ∃ j : Fin 5, j.castSucc = v i := fun i => Fin.exists_castSucc_eq.2 (h i)
  choose w hw using this
  have hi : Function.Injective w := fun a b hab => hv (by rw [← hw, ← hw, hab])
  have hb := hi.bijective_of_finite
  unfold legs
  simp only [← hw]
  rw [hb.sum_comp (fun j : Fin 5 => if j.castSucc ∈ ({4, 5} : Finset (Fin 6)) then 0 else 1)]
  decide

section
variable (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q)

/-- Dual structure constants. -/
def fd (a b d : Fin 6) : ℝ := if a = 5 then H ![5, b, d] else f a b d
/-- Dual three-form. -/
noncomputable def Hd : Ten 6 3 := fun v =>
  H v + eW 5 (fun u : Fin 2 → Fin 6 => f 5 (u 0) (u 1) - H (Fin.cons 5 u)) v
/-- Dual two-form. -/
noncomputable def W2 : Ten 6 2 := fun v => F 3 (Fin.cons 5 v) - eW 5 (F 1) v
/-- Dual four-form. -/
noncomputable def W4 : Ten 6 4 := fun v => F 5 (Fin.cons 5 v) - eW 5 (F 3) v
/-- Dual RR forms. -/
noncomputable def Fd : (q : ℕ) → Ten 6 q
  | 2 => W2 F
  | 4 => W4 F
  | _ => 0
end

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

theorem Fd_zero (q : ℕ) (h2 : q ≠ 2) (h4 : q ≠ 4) : Fd F q = 0 := by
  unfold Fd; split
  · exact absurd rfl h2
  · exact absurd rfl h4
  · rfl

namespace Sys5
variable (s : Sys5 {4, 5} f H F J Λ t) (hc : ∀ a b, f a 5 b = 0)
include s

theorem F5nc (v) (h : ∀ i, v i ≠ 5) : F 5 v = 0 := by
  by_cases hi : Function.Injective v
  · exact s.p5 v (by rw [legs_nc5 hi h]; decide)
  · by_contra h0; exact hi ((s.E.altF 5).inj h0)

theorem F1_5 : F 1 ![5] = 0 := s.p1 _ (by decide)

theorem altP : Alt (fun u : Fin 4 → Fin 6 => F 5 (Fin.cons 5 u)) := (s.E.altF 5).contract 5
theorem altQ : Alt (fun u : Fin 2 → Fin 6 => F 3 (Fin.cons 5 u)) := (s.E.altF 3).contract 5
theorem altW2 : Alt (W2 F) := alt_sub s.altQ (alt_eW _ _)
theorem altW4 : Alt (W4 F) := alt_sub s.altP (alt_eW _ _)
theorem altHd : Alt (Hd f H) := alt_add s.E.altH (alt_eW _ _)
theorem altFd (q) : Alt (Fd F q) := by
  by_cases h2 : q = 2
  · subst h2; exact s.altW2
  by_cases h4 : q = 4
  · subst h4; exact s.altW4
  rw [Fd_zero q h2 h4]; exact alt_zero

theorem altf5 : Alt (fun u : Fin 2 → Fin 6 => f 5 (u 0) (u 1)) := by
  have e : (fun u : Fin 2 → Fin 6 => f 5 (u 0) (u 1))
      = fun v => 1 / 2 * asym (fun u : Fin 2 → Fin 6 => f 5 (u 0) (u 1)) v := by
    funext v; rw [asym_two]
    show f 5 (v 0) (v 1) = 1 / 2 * (f 5 (v 0) (v 1) - f 5 (v 1) (v 0))
    rw [s.E.anti 5 (v 1) (v 0)]; ring
  rw [e]; exact alt_smul _ (alt_asym _)

theorem altU : Alt (fun u : Fin 2 → Fin 6 => f 5 (u 0) (u 1) - H (Fin.cons 5 u)) :=
  alt_sub s.altf5 (s.E.altH.contract 5)

theorem W2nc {a b} (ha : a ≠ 5) (hb : b ≠ 5) : W2 F ![a, b] = F 3 ![5, a, b] := by
  show F 3 (Fin.cons 5 ![a, b]) - eW 5 (F 1) ![a, b] = _
  rw [eW_nc 5 (s.E.altF 1) (nc2 ha hb), sub_zero]; rfl
theorem W2c (u) : W2 F (Fin.cons 5 u) = -F 1 u := by
  show F 3 (Fin.cons 5 (Fin.cons 5 u)) - eW 5 (F 1) (Fin.cons 5 u) = _
  rw [(s.E.altF 3).eq_zero (i := 0) (j := 1) (by decide) rfl]
  by_cases h : ∀ i, u i ≠ 5
  · rw [eW_cons 5 (s.E.altF 1) h]; ring
  · push Not at h
    rw [eW_cons_zero 5 h]
    obtain ⟨i, hi⟩ := h
    have : u = ![5] := by funext k; rw [Subsingleton.elim k i, hi]; fin_cases i; rfl
    rw [this, s.F1_5]; ring
theorem W25 (a) : W2 F ![5, a] = -F 1 ![a] := s.W2c ![a]
theorem W2_5 (a) : W2 F ![a, 5] = F 1 ![a] := by rw [s.altW2.two, s.W25]; ring

theorem W4nc {v} (h : ∀ i, v i ≠ 5) : W4 F v = F 5 (Fin.cons 5 v) := by
  show F 5 (Fin.cons 5 v) - eW 5 (F 3) v = _
  rw [eW_nc 5 (s.E.altF 3) h, sub_zero]
theorem W4c {u} (h : ∀ i, u i ≠ 5) : W4 F (Fin.cons 5 u) = -F 3 u := by
  show F 5 (Fin.cons 5 (Fin.cons 5 u)) - eW 5 (F 3) (Fin.cons 5 u) = _
  rw [(s.E.altF 5).eq_zero (i := 0) (j := 1) (by decide) rfl, eW_cons 5 (s.E.altF 3) h]; ring
theorem W4n {a b c d} (ha : a ≠ 5) (hb : b ≠ 5) (hc : c ≠ 5) (hd : d ≠ 5) :
    W4 F ![a, b, c, d] = F 5 ![5, a, b, c, d] := s.W4nc (nc4 ha hb hc hd)
theorem W45 {b c d} (hb : b ≠ 5) (hc : c ≠ 5) (hd : d ≠ 5) :
    W4 F ![5, b, c, d] = -F 3 ![b, c, d] := s.W4c (nc3 hb hc hd)
theorem W4_5 {b c d} (hb : b ≠ 5) (hc : c ≠ 5) (hd : d ≠ 5) :
    W4 F ![b, 5, c, d] = F 3 ![b, c, d] := by rw [s.altW4.s4a, s.W45 hb hc hd]; ring
theorem W4__5 {b c d} (hb : b ≠ 5) (hc : c ≠ 5) (hd : d ≠ 5) :
    W4 F ![b, c, d, 5] = F 3 ![b, c, d] := by
  rw [s.altW4.s4c, s.altW4.s4b, s.altW4.s4a, s.W45 hb hc hd]; ring

theorem fd_5 (b d) : fd f H 5 b d = H ![5, b, d] := if_pos rfl
omit s in
theorem fd_n {a} (h : a ≠ 5) (b d) : fd f H a b d = f a b d := if_neg h
theorem H55 (b) : H ![5, 5, b] = 0 := s.E.altH.eq_zero (i := 0) (j := 1) (by decide) rfl
theorem H5_5 (b) : H ![5, b, 5] = 0 := s.E.altH.eq_zero (i := 0) (j := 2) (by decide) rfl

theorem Hdnc {v} (h : ∀ i, v i ≠ 5) : Hd f H v = H v := by
  show H v + eW 5 _ v = _
  rw [eW_nc 5 s.altU h, add_zero]
theorem Hdn {a b d} (ha : a ≠ 5) (hb : b ≠ 5) (hd : d ≠ 5) : Hd f H ![a, b, d] = H ![a, b, d] :=
  s.Hdnc (nc3 ha hb hd)

include hc
theorem hc' (a b) : f a b 5 = 0 := by rw [s.E.anti, hc, neg_zero]
theorem fd_2 (a d) : fd f H a 5 d = 0 := by
  unfold fd; split_ifs
  · exact s.H55 d
  · exact hc a d
theorem fd_3 (a b) : fd f H a b 5 = 0 := by
  unfold fd; split_ifs
  · exact s.H5_5 b
  · exact s.hc' hc a b

theorem Hdc (u : Fin 2 → Fin 6) : Hd f H (Fin.cons 5 u) = f 5 (u 0) (u 1) := by
  show H (Fin.cons 5 u) + eW 5 _ (Fin.cons 5 u) = _
  by_cases h : ∀ i, u i ≠ 5
  · rw [eW_cons 5 s.altU h]; ring
  · push Not at h
    rw [eW_cons_zero 5 h]
    obtain ⟨i, hi⟩ := h
    rw [s.E.altH.eq_zero (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm (by simp [hi])]
    fin_cases i
    · have : u 0 = 5 := hi
      rw [this, hc]; ring
    · have : u 1 = 5 := hi
      rw [this, s.hc' hc]; ring
theorem Hd5 (b d) : Hd f H ![5, b, d] = f 5 b d := s.Hdc hc ![b, d]
theorem Hd_5 (b d) : Hd f H ![b, 5, d] = -f 5 b d := by rw [s.altHd.s3a, s.Hd5 hc]
theorem Hd__5 (b d) : Hd f H ![b, d, 5] = f 5 b d := by rw [s.altHd.s3b, s.Hd_5 hc]; ring

/-! ## Algebra -/

theorem fd_anti (a b d) : fd f H a b d = -fd f H a d b := by
  unfold fd; split_ifs
  · exact s.E.altH.s3b 5 b d
  · exact s.E.anti a b d

theorem fd_jac (e a b d) : ∑ u, (fd f H u a b * fd f H e u d + fd f H u b d * fd f H e u a
    + fd f H u d a * fd f H e u b) = 0 := by
  by_cases he : e = 5
  · subst he
    have h := s.E.dH ![5, a, b, d]
    rw [dext_three s.E.anti s.E.altH] at h
    rw [← h, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [hc, hc, hc, s.fd_5, s.fd_5, s.fd_5, s.E.altH.s3a u 5 d, s.E.altH.s3a u 5 b, s.E.altH.s3a u 5 a]
    by_cases hu : u = 5
    · subst hu; simp only [s.H55]; ring
    · rw [fd_n hu, fd_n hu, fd_n hu, s.E.anti u d a]; ring
  · rw [← s.E.jac e a b d]
    refine sum_congr rfl fun u _ => ?_
    rw [fd_n he, fd_n he, fd_n he]
    by_cases hu : u = 5
    · subst hu; simp only [hc]; ring
    · rw [fd_n hu, fd_n hu, fd_n hu]

theorem fd_unim (b) : ∑ a, fd f H a a b = 0 := by
  rw [← s.E.unim b]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = 5
  · subst ha; rw [s.fd_5, s.H55, hc]
  · rw [fd_n ha]

theorem Hd_closed (v) : dext (fd f H) (Hd f H) v = 0 := by
  have an := s.fd_anti hc
  refine alt_zero5 (m := 3) (Alt.dext _ _) (fun v h => ?_) (fun u => ?_) v
  · have hv : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have D : ∀ a b c d, c ≠ 5 → d ≠ 5 → ∑ u, fd f H u a b * Hd f H ![u, c, d]
        = ∑ u, f u a b * H ![u, c, d] + (H ![5, a, b] * f 5 c d - f 5 a b * H ![5, c, d]) := by
      intro a b c d hc' hd
      rw [sum_except 5 (fun u => fd f H u a b * Hd f H ![u, c, d]) (fun u => f u a b * H ![u, c, d])
        (fun u hu => by rw [fd_n hu, s.Hdn hu hc' hd]), s.fd_5, s.Hd5 hc]
    have e := s.E.dH ![v 0, v 1, v 2, v 3]
    rw [dext_three s.E.anti s.E.altH] at e
    rw [hv]
    show dext (fd f H) (Hd f H) ![v 0, v 1, v 2, v 3] = 0
    rw [dext_three an s.altHd]
    simp only [sum_add_distrib, sum_sub_distrib] at e ⊢
    rw [D _ _ _ _ h2 h3, D _ _ _ _ h1 h3, D _ _ _ _ h1 h2, D _ _ _ _ h0 h3, D _ _ _ _ h0 h2, D _ _ _ _ h0 h1]
    linear_combination e
  · have hu : (Fin.cons 5 u : Fin 4 → Fin 6) = ![5, u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
    show dext (fd f H) (Hd f H) (Fin.cons 5 u : Fin 4 → Fin 6) = 0
    rw [hu, dext_three an s.altHd]
    rw [neg_eq_zero, ← s.E.jac 5 (u 0) (u 1) (u 2), ← neg_inj, ← sum_neg_distrib, s.E.jac, neg_zero,
      ← s.E.jac 5 (u 0) (u 1) (u 2)]
    refine sum_congr rfl fun w _ => ?_
    rw [s.fd_2 hc, s.fd_2 hc, s.fd_2 hc, s.Hd_5 hc, s.Hd_5 hc, s.Hd_5 hc]
    by_cases hw : w = 5
    · subst hw; simp only [hc]; ring
    · rw [fd_n hw, fd_n hw, fd_n hw, s.E.anti w (u 2) (u 0)]; ring

theorem W2_closed (v) : dext (fd f H) (W2 F) v = 0 := by
  have an := s.fd_anti hc
  refine alt_zero5 (m := 2) (Alt.dext _ _) (fun v h => ?_) (fun u => ?_) v
  · have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have D : ∀ a b d, d ≠ 5 → ∑ u, fd f H u a b * W2 F ![u, d]
        = -∑ u, f u a b * F 3 ![u, 5, d] - H ![5, a, b] * F 1 ![d] := by
      intro a b d hd
      rw [← sum_neg_distrib, sum_except 5 (fun u => fd f H u a b * W2 F ![u, d])
        (fun u => -(f u a b * F 3 ![u, 5, d]))
        (fun u hu => by rw [fd_n hu, s.W2nc hu hd, (s.E.altF 3).s3a u 5 d]; ring), s.fd_5, s.W25,
        (s.E.altF 3).eq_zero (v := ![5, 5, d]) (i := 0) (j := 1) (by decide) rfl]; ring
    have e := s.b3 5 (v 0) (v 1) (v 2)
    rw [s.J4 _ ⟨0, by simp⟩, s.F1_5] at e
    simp only [hc, zero_mul, zero_add, sub_zero, zero_sub] at e
    rw [hv]
    show dext (fd f H) (W2 F) ![v 0, v 1, v 2] = 0
    rw [dext_two an]
    simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_const_zero] at e ⊢
    rw [D _ _ _ h2, D _ _ _ h0, D _ _ _ h1, s.E.altH.s3b 5 (v 2) (v 0)]
    have g : ∑ u, f u (v 2) (v 0) * F 3 ![u, 5, v 1] = -∑ u, f u (v 0) (v 2) * F 3 ![u, 5, v 1] := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [s.E.anti u (v 2) (v 0)]; ring
    rw [g]
    linear_combination (-1 : ℝ) * e
  · have hu : (Fin.cons 5 u : Fin 3 → Fin 6) = ![5, u 0, u 1] := by funext i; fin_cases i <;> rfl
    show dext (fd f H) (W2 F) (Fin.cons 5 u : Fin 3 → Fin 6) = 0
    rw [hu, dext_two an, neg_eq_zero, ← s.d1 (u 0) (u 1)]
    refine sum_congr rfl fun w _ => ?_
    rw [s.fd_2 hc, s.fd_3 hc, s.W2_5]
    by_cases hw : w = 5
    · subst hw; rw [s.F1_5]; ring
    · rw [fd_n hw]; ring

end Sys5
end QGdS
#print axioms QGdS.top4
#print axioms QGdS.Sys5.fd_jac
#print axioms QGdS.Sys5.Hd_closed
#print axioms QGdS.Sys5.W2_closed
