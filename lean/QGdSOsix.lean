import QGdSTorus
import QGdSTrace

/-! # One set of O6-planes, `d = 4`: the identity for the Killing form (equation (o6bps))

For `[e_i, e_j] = ε_{ijk} E^k`, `[E^k, e_l] = ε^{kmp} Q_{pl} e_m` the left side below, `-½ ∑_{g₁} K(e_x, e_x)` with
the Killing form `K`, is `-2 tr Q`. Here it is written without choosing the basis `E^k`, so it holds for every algebra. -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {n q m : ℕ}

/-- The Killing form, `K(e_x, e_y) = tr (ad e_x ad e_y)`. -/
def kill (f : Fin n → Fin n → Fin n → ℝ) (x y : Fin n) : ℝ := ∑ a, ∑ c, f a x c * f c y a

theorem sum_compl3 {I : Finset (Fin n)} (h : (Iᶜ).card = 3) (g : Fin n → ℝ) :
    ∑ x ∈ Iᶜ, g x = g ((Iᶜ).orderEmbOfFin h 0) + g ((Iᶜ).orderEmbOfFin h 1)
      + g ((Iᶜ).orderEmbOfFin h 2) := by
  have := sum_map univ ((Iᶜ).orderEmbOfFin h).toEmbedding g
  rw [map_orderEmbOfFin_univ, Fin.sum_univ_three] at this
  exact this

theorem leg_count {A : Ten n (m + 1)} (hA : Alt A) (I : Finset (Fin n)) :
    ∑ v, (legs I v : ℝ) * A v ^ 2 = ((m + 1).factorial : ℝ) * ∑ x ∈ Iᶜ, cip A A x x := by
  have h : ∀ x, ((m + 1).factorial : ℝ) * cip A A x x
      = ∑ v, ∑ i, (if v i = x then A v ^ 2 else 0) := by
    intro x
    rw [count_dir hA]; unfold cip
    simp only [← sq]
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [mul_sum, sum_congr rfl fun x _ => h x, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  unfold legs; push_cast
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  by_cases hi : v i ∈ I <;> simp [hi]

theorem leg_const {A : Ten n (m + 1)} (hA : Alt A) (I : Finset (Fin n)) (l : ℕ)
    (h : ∀ v, A v ≠ 0 → legs I v = l) : ∑ x ∈ Iᶜ, cip A A x x = l * nsq A := by
  have h1 := leg_count hA I
  have h2 : ∑ v, (legs I v : ℝ) * A v ^ 2 = l * ∑ v, A v * A v := by
    rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
    by_cases hv : A v = 0
    · simp [hv]
    · rw [h v hv, sq]
  rw [h2] at h1
  have h3 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  unfold nsq ip
  rw [mul_left_comm, h1, ← mul_assoc, one_div_mul_cancel h3, one_mul]

theorem legs_bound {v : Fin q → Fin n} (hv : Function.Injective v) (I : Finset (Fin n)) :
    legs I v ≤ (Iᶜ).card ∧ q ≤ legs I v + I.card := by
  classical
  have e1 : legs I v = (univ.filter fun i => v i ∉ I).card := by
    unfold legs; rw [card_filter]
    exact sum_congr rfl fun i _ => by by_cases h : v i ∈ I <;> simp [h]
  have e2 : ∑ i, (if v i ∈ I then 1 else 0) = (univ.filter fun i => v i ∈ I).card :=
    (card_filter _ _).symm
  have e3 : legs I v + ∑ i, (if v i ∈ I then 1 else 0) = q := by
    unfold legs; rw [← sum_add_distrib]
    have : ∀ i, ((if v i ∈ I then 0 else 1) + if v i ∈ I then 1 else 0) = 1 := by
      intro i; by_cases h : v i ∈ I <;> simp [h]
    simp [this]
  have b1 : (univ.filter fun i => v i ∉ I).card ≤ (Iᶜ).card :=
    card_le_card_of_injOn v (fun i hi => by simpa using hi) hv.injOn
  have b2 : (univ.filter fun i => v i ∈ I).card ≤ I.card :=
    card_le_card_of_injOn v (fun i hi => by simpa using hi) hv.injOn
  omega

theorem Alt.inj {A : Ten n q} (hA : Alt A) {v} (h : A v ≠ 0) : Function.Injective v := by
  intro i j e; by_contra hij; exact h (hA.eq_zero hij e)

/-- The three-form `H` with an odd number of transverse legs, `#Iᶜ = 3`. -/
theorem H_count {I : Finset (Fin n)} (hI : (Iᶜ).card = 3) {H : Ten n 3} (hH : Alt H)
    (pH : ∀ v, Odd (legs I v + 1) → H v = 0) :
    ∑ x ∈ Iᶜ, cip H H x x = nsq H + 2 * H ((Iᶜ).orderEmbOfFin hI) ^ 2 := by
  set h := H ((Iᶜ).orderEmbOfFin hI)
  have f3 : (((2 + 1).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have f3' : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have h1 : ∑ v : Fin 3 → Fin n, (legs I v : ℝ) * H v ^ 2 = 6 * ∑ x ∈ Iᶜ, cip H H x x := by
    have := leg_count hH I
    rw [f3] at this; exact this
  have h2 : ∀ v : Fin 3 → Fin n, (legs I v : ℝ) * H v ^ 2
      = H v * H v + 2 * h ^ 2 * (perpVol I 3 v * perpVol I 3 v) := by
    intro v
    rcases Torus.pv_cases hI v with ⟨σ, rfl⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e⟩
    · have hl : legs I (⇑((Iᶜ).orderEmbOfFin hI) ∘ σ) = 3 := by
        have : ∀ i, (⇑((Iᶜ).orderEmbOfFin hI) ∘ σ) i ∉ I := fun i =>
          mem_compl.1 (orderEmbOfFin_mem (Iᶜ) hI (σ i))
        unfold legs; simp only [this, if_false]; simp
      rw [Torus.pv_perm, hH, hl]
      have := sg_mul_self σ
      show ((3 : ℕ) : ℝ) * (sg σ * h) ^ 2 = sg σ * h * (sg σ * h) + 2 * h ^ 2 * (sg σ * sg σ)
      push_cast; ring
    · rw [Torus.pv_zero hi]
      by_cases h0 : H v = 0
      · simp [h0]
      have b1 : legs I v ≤ 2 := by
        have a : ∀ j, (if v j ∈ I then 0 else 1) ≤ 1 := fun j => by split_ifs <;> simp
        have a0 := a 0; have a1 := a 1; have a2 := a 2
        have ai : (if v i ∈ I then 0 else 1) = 0 := if_pos hi
        unfold legs; rw [Fin.sum_univ_three]
        fin_cases i
        · change (if v 0 ∈ I then 0 else 1) = 0 at ai; omega
        · change (if v 1 ∈ I then 0 else 1) = 0 at ai; omega
        · change (if v 2 ∈ I then 0 else 1) = 0 at ai; omega
      have b2 : ¬ Odd (legs I v + 1) := fun h => h0 (pH v h)
      have : legs I v = 1 := by rw [Nat.odd_iff] at b2; omega
      rw [this]; push_cast; ring
    · rw [hH.eq_zero hij e, (Torus.pv_alt I 3).eq_zero hij e]; ring
  rw [sum_congr rfl fun v _ => h2 v, sum_add_distrib, ← mul_sum] at h1
  have h3 : nsq (perpVol I 3) = 1 := Torus.nsq_pv hI
  unfold nsq ip at h3 ⊢
  rw [f3'] at h3 ⊢
  have h4 : ∑ v, perpVol I 3 v * perpVol I 3 v = 6 := by linarith
  rw [h4] at h1
  linarith

/-- The curvature of the transverse directions, summed. -/
theorem ric_perp {f : Fin n → Fin n → Fin n → ℝ} (an : ∀ a b c, f a b c = -f a c b)
    {I : Finset (Fin n)} (pf : ∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0) :
    ∑ x ∈ Iᶜ, ric f x x = -(1 / 2) * ∑ x ∈ Iᶜ, kill f x x
      - 1 / 2 * ∑ a, ∑ x ∈ Iᶜ, ∑ c ∈ Iᶜ, f a x c ^ 2 := by
  set χ : Fin n → ℝ := fun x => if x ∈ I then 0 else 1 with hχ
  have cv : ∀ g : Fin n → ℝ, ∑ x ∈ Iᶜ, g x = ∑ x, χ x * g x := by
    intro g
    rw [← sum_subset (subset_univ Iᶜ)]
    · refine sum_congr rfl fun x hx => ?_
      have : x ∉ I := mem_compl.1 hx
      simp [hχ, this]
    · intro x _ hx
      have : x ∈ I := by by_contra h; exact hx (mem_compl.2 h)
      simp [hχ, this]
  have w : ∀ a x c, (χ x + χ c - χ a) * f a x c ^ 2 = 2 * (χ x * (χ c * f a x c ^ 2)) := by
    intro a x c
    by_cases h : Odd (legs I ![a, x, c])
    · rw [pf _ _ _ h]; ring
    · rw [show legs I ![a, x, c] = (if a ∈ I then 0 else 1) + (if x ∈ I then 0 else 1)
        + (if c ∈ I then 0 else 1) by unfold legs; rw [Fin.sum_univ_three]; rfl] at h
      by_cases ha : a ∈ I <;> by_cases hx : x ∈ I <;> by_cases hc : c ∈ I <;>
        first
        | (simp only [hχ, ha, hx, hc, if_true, if_false]; ring1)
        | (exfalso; apply h; simp only [ha, hx, hc, if_true, if_false]; decide)
  have T2 : ∑ a, ∑ x, ∑ c, χ c * f a x c ^ 2 = ∑ a, ∑ x, ∑ c, χ x * f a x c ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun c _ => by rw [an a c x]; ring
  have W : ∑ a, ∑ x, ∑ c, (χ x + χ c - χ a) * f a x c ^ 2
      = 2 * ∑ a, ∑ x ∈ Iᶜ, ∑ c ∈ Iᶜ, f a x c ^ 2 := by
    simp only [w, cv, mul_sum]
  have S : ∑ a, ∑ x, ∑ c, (χ x + χ c - χ a) * f a x c ^ 2
      = ∑ a, ∑ x, ∑ c, χ x * f a x c ^ 2 + ∑ a, ∑ x, ∑ c, χ c * f a x c ^ 2
        - ∑ a, ∑ x, ∑ c, χ a * f a x c ^ 2 := by
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  have R2 : ∑ x ∈ Iᶜ, ∑ a, ∑ c, f a x c * f a x c = ∑ a, ∑ x, ∑ c, χ x * f a x c ^ 2 := by
    rw [cv]; simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_congr rfl fun c _ => by ring
  have R3 : ∑ x ∈ Iᶜ, ∑ b, ∑ c, f x b c * f x b c = ∑ a, ∑ x, ∑ c, χ a * f a x c ^ 2 := by
    rw [cv]; simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_congr rfl fun c _ => by ring
  have R0 : ∑ x ∈ Iᶜ, ric f x x = -(1 / 2) * ∑ x ∈ Iᶜ, kill f x x
      - 1 / 2 * ∑ x ∈ Iᶜ, ∑ a, ∑ c, f a x c * f a x c
      + 1 / 4 * ∑ x ∈ Iᶜ, ∑ b, ∑ c, f x b c * f x b c := by
    unfold ric kill
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [R0, R2, R3]
  rw [S, T2] at W
  linarith

/-- **Equation (o6bps)**, for every solution with one set of O6-planes/D6-branes, `d = 4`, any `Λ`:
`-½ ∑_{g₁} K(e_x, e_x) = 2Λ + |F₂ - ω|² + (F₀ + h)² + |F₄|² + |F₆|²`, with `ω` built from the brackets of
transverse vectors and `h` the transverse component of `H`. No flux equation is used. -/
theorem o6_identity {D : Config 6} (hD : D.Core) (hA : ∀ q, Odd q → D.F q = 0) {I : Finset (Fin 6)}
    (hI : (Iᶜ).card = 3) (hO : D.O I) (h : ∀ J, J ≠ I → D.t J = 0) (i j k : Fin 6)
    (hi : (Iᶜ).orderEmbOfFin hI 0 = i) (hj : (Iᶜ).orderEmbOfFin hI 1 = j)
    (hk : (Iᶜ).orderEmbOfFin hI 2 = k) :
    -(1 / 2) * ∑ x ∈ Iᶜ, kill D.f x x = 2 * D.Λ
      + ∑ a, ((D.F 2 ![i, a] - D.ε I * D.f a j k) ^ 2 + (D.F 2 ![j, a] - D.ε I * D.f a k i) ^ 2
        + (D.F 2 ![k, a] - D.ε I * D.f a i j) ^ 2)
      + (D.F 0 ![] + D.ε I * D.H ![i, j, k]) ^ 2 + nsq (D.F 4) + nsq (D.F 6) := by
  have cI : I.card = 3 := by
    have := card_compl I; rw [Fintype.card_fin, hI] at this; omega
  have an := hD.anti
  have hs : D.ε I ^ 2 = 1 := hD.sign I
  have ev : (⇑((Iᶜ).orderEmbOfFin hI) : Fin 3 → Fin 6) = ![i, j, k] := by
    funext x; fin_cases x
    exacts [hi, hj, hk]
  -- trace equations
  obtain ⟨t1, t2, t3⟩ := hD.p6 hA (fun J hJ => h J fun e => hJ (e ▸ hI))
  have T : ∑ J, D.t J = D.t I := sum_eq_single I (fun J _ hJ => h J hJ) (by simp)
  rw [T] at t1
  rw [nsq0 (D.F 0) ![]] at t2 t3
  -- legs
  have l2 : ∀ v, D.F 2 v ≠ 0 → legs I v = 1 := by
    intro v hv
    have a := legs_bound ((hD.altF 2).inj hv) I
    have b : ¬ Odd (legs I v + 1) := fun hh =>
      hv (hD.parF hO hI 2 1 0 1 (by norm_num) (by norm_num) v hh)
    rw [Nat.odd_iff] at b
    have : legs I v ≤ 2 := by
      unfold legs; rw [Fin.sum_univ_two]; split_ifs <;> simp
    omega
  have l4 : ∀ v, D.F 4 v ≠ 0 → legs I v = 2 := by
    intro v hv
    have a := legs_bound ((hD.altF 4).inj hv) I
    have b : ¬ Odd (legs I v + 0) := fun hh =>
      hv (hD.parF hO hI 4 0 (-1) 1 (by norm_num) (by norm_num) v hh)
    rw [Nat.odd_iff] at b; omega
  have l6 : ∀ v, D.F 6 v ≠ 0 → legs I v = 3 := by
    intro v hv
    have a := legs_bound ((hD.altF 6).inj hv) I
    omega
  have c2 := leg_const (hD.altF 2) I 1 l2
  have c4 := leg_const (hD.altF 4) I 2 l4
  have c6 := leg_const (hD.altF 6) I 3 l6
  have cH := H_count hI hD.altH (hD.parH hO)
  rw [ev] at cH
  push_cast at c2 c4 c6
  -- Einstein equations of the transverse directions
  have E : ∑ x ∈ Iᶜ, ric D.f x x = 1 / 2 * (nsq D.H + 2 * D.H ![i, j, k] ^ 2)
      + 1 / 2 * (nsq (D.F 2) + 2 * nsq (D.F 4) + 3 * nsq (D.F 6)) - 3 / 4 * (D.t I + D.F2) := by
    have e : ∀ x ∈ Iᶜ, ric D.f x x = 1 / 2 * cip D.H D.H x x
        + 1 / 2 * (cip (D.F 2) (D.F 2) x x + cip (D.F 4) (D.F 4) x x + cip (D.F 6) (D.F 6) x x)
        - 1 / 4 * (D.t I + D.F2) := by
      intro x hx
      have hx' : x ∉ I := mem_compl.1 hx
      have s0 : ∑ J, (if x ∈ J then D.t J else 0) = 0 := by
        refine sum_eq_zero fun J _ => ?_
        by_cases hJ : J = I
        · rw [hJ, if_neg hx']
        · rw [h J hJ, ite_self]
      rw [hD.ein x x, if_pos rfl, T, s0]
      simp only [sum_range_succ, sum_range_zero, hA 1 (by decide), hA 3 (by decide), hA 5 (by decide),
        cip_zero, Nat.reduceAdd]
      ring
    rw [sum_congr rfl e]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hI, cH, c4, c6, c2]
    simp only [nsmul_eq_mul]; push_cast; ring
  -- `|F₂|²` and `|ω|²` in components
  have n2 : nsq (D.F 2) = ∑ a, (D.F 2 ![i, a] ^ 2 + D.F 2 ![j, a] ^ 2 + D.F 2 ![k, a] ^ 2) := by
    have c2' : nsq (D.F 2) = ∑ x ∈ Iᶜ, cip (D.F 2) (D.F 2) x x := by linarith
    rw [c2', sum_compl3 hI, hi, hj, hk, cip2, cip2, cip2]
    simp only [sum_add_distrib, sq]
  have nA : 1 / 2 * ∑ a, ∑ x ∈ Iᶜ, ∑ c ∈ Iᶜ, D.f a x c ^ 2
      = ∑ a, (D.f a j k ^ 2 + D.f a k i ^ 2 + D.f a i j ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [sum_compl3 hI, hi, hj, hk]
    have z : ∀ x, D.f a x x = 0 := fun x => by linarith [an a x x]
    rw [z, z, z, an a k j, an a i k, an a j i]; ring
  -- Bianchi identity
  have B : ∑ a, (D.F 2 ![i, a] * D.f a j k + D.F 2 ![j, a] * D.f a k i + D.F 2 ![k, a] * D.f a i j)
      = D.ε I * D.t I + D.H ![i, j, k] * D.F 0 ![] := by
    have b := hD.bi2 ((Iᶜ).orderEmbOfFin hI)
    rw [src_at D I hI, ev, dext_two an] at b
    have w : wedge D.H (D.F 0) ![i, j, k] = D.H ![i, j, k] * D.F 0 ![] := by
      have := Torus.wedge_split hD.altH (hD.altF 0) (![i, j, k] : Fin (3 + 0) → Fin 6)
        (fun w ⟨_, x, _⟩ => x.elim0)
      rw [this]
      exact congrArg₂ (· * ·) (congrArg D.H (funext fun x => by fin_cases x <;> rfl))
        (congrArg (D.F 0) (Subsingleton.elim _ _))
    rw [w] at b
    rw [← sub_eq_iff_eq_add, ← b, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [(hD.altF 2).two u k, (hD.altF 2).two u i, (hD.altF 2).two u j]; ring
  have sq2 : ∑ a, ((D.F 2 ![i, a] - D.ε I * D.f a j k) ^ 2 + (D.F 2 ![j, a] - D.ε I * D.f a k i) ^ 2
        + (D.F 2 ![k, a] - D.ε I * D.f a i j) ^ 2)
      = nsq (D.F 2) - 2 * D.ε I * (D.ε I * D.t I + D.H ![i, j, k] * D.F 0 ![])
        + ∑ a, (D.f a j k ^ 2 + D.f a k i ^ 2 + D.f a i j ^ 2) := by
    rw [n2, ← B, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    linear_combination (D.f a j k ^ 2 + D.f a k i ^ 2 + D.f a i j ^ 2) * hs
  have R := ric_perp an (I := I) (hD.projf I hO)
  rw [nA, E] at R
  rw [sq2]
  linear_combination -R - (3 / 4) * t3 + (5 / 4) * t1 - (7 / 4) * t2
    + (2 * D.t I - D.H ![i, j, k] ^ 2) * hs

/-- One set of O6-planes/D6-branes, `d = 4`: a solution with `Λ > 0` needs a Killing form whose
trace over the transverse directions is negative. This excludes all algebras with vanishing Killing
form, in particular the nilpotent ones. -/
theorem no_deSitter_O6_of_killing {D : Config 6} (hD : D.Core) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hK : 0 ≤ ∑ x ∈ Iᶜ, kill D.f x x) : ¬ 0 < D.Λ := by
  intro hL
  have hc : (Iᶜ).card = 3 := by rw [card_compl, hI]; rfl
  have T : ∑ J, D.t J = D.t I := sum_eq_single I (fun J _ hJ => h J hJ) (by simp)
  have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
  have h1 := hD.L1
  rw [T] at h1
  have hO : D.O I := by by_contra h'; linarith [hD.dbrane _ h']
  have hA : ∀ q, Odd q → D.F q = 0 := by
    rcases hD.type with hA | hB
    · exact hA
    · have := hD.iib_t (by norm_num) hB I (by omega) (by omega) (by omega)
      linarith
  have e := o6_identity hD hA hc hO h _ _ _ rfl rfl rfl
  have p : 0 ≤ ∑ a, ((D.F 2 ![(Iᶜ).orderEmbOfFin hc 0, a] - D.ε I * D.f a ((Iᶜ).orderEmbOfFin hc 1)
      ((Iᶜ).orderEmbOfFin hc 2)) ^ 2 + (D.F 2 ![(Iᶜ).orderEmbOfFin hc 1, a] - D.ε I *
      D.f a ((Iᶜ).orderEmbOfFin hc 2) ((Iᶜ).orderEmbOfFin hc 0)) ^ 2
      + (D.F 2 ![(Iᶜ).orderEmbOfFin hc 2, a] - D.ε I * D.f a ((Iᶜ).orderEmbOfFin hc 0)
      ((Iᶜ).orderEmbOfFin hc 1)) ^ 2) := sum_nonneg fun _ _ => by positivity
  have p4 := nsq_nonneg (D.F 4); have p6 := nsq_nonneg (D.F 6)
  have p0 := sq_nonneg (D.F 0 ![] + D.ε I * D.H ![(Iᶜ).orderEmbOfFin hc 0, (Iᶜ).orderEmbOfFin hc 1,
    (Iᶜ).orderEmbOfFin hc 2])
  linarith

end QGdS
#print axioms QGdS.o6_identity
#print axioms QGdS.no_deSitter_O6_of_killing
