import QGdSTorus

/-! # Forms in components: volume forms, inner products, wedge products -/

namespace QGdSEx
open Finset QGdS QGdS.Torus

variable {n p q m k : ℕ}

theorem pv_mem {I : Finset (Fin n)} {v : Fin k → Fin n} (h : perpVol I k v ≠ 0) (i) : v i ∉ I :=
  fun hi => h (pv_zero hi)

theorem pv_mul_ne {I J : Finset (Fin n)} (hIJ : I ≠ J) (v : Fin k → Fin n) :
    perpVol I k v * perpVol J k v = 0 := by
  by_contra h
  have h1 : perpVol I k v ≠ 0 := fun e => h (by rw [e, zero_mul])
  have h2 : perpVol J k v ≠ 0 := fun e => h (by rw [e, mul_zero])
  apply hIJ; ext x
  constructor
  · intro hx; by_contra hx'
    obtain ⟨i, hi⟩ := mem_of_pv h2 hx'
    exact pv_mem h1 i (by rw [hi]; exact hx)
  · intro hx; by_contra hx'
    obtain ⟨i, hi⟩ := mem_of_pv h1 hx'
    exact pv_mem h2 i (by rw [hi]; exact hx)

theorem ip_pv_ne {I J : Finset (Fin n)} (hIJ : I ≠ J) : ip (perpVol I k) (perpVol J k) = 0 := by
  unfold ip; rw [sum_eq_zero fun v _ => pv_mul_ne hIJ v, mul_zero]

theorem pv_cross {I J : Finset (Fin n)} (hd : Disjoint Iᶜ Jᶜ) (x y : Fin n) (v : Fin (m + 1) → Fin n) :
    perpVol I (m + 1 + 1) (Fin.cons x v) * perpVol J (m + 1 + 1) (Fin.cons y v) = 0 := by
  by_contra h
  have h1 : perpVol I (m + 1 + 1) (Fin.cons x v) ≠ 0 := fun e => h (by rw [e, zero_mul])
  have h2 : perpVol J (m + 1 + 1) (Fin.cons y v) ≠ 0 := fun e => h (by rw [e, mul_zero])
  have a := pv_mem h1 (Fin.succ 0)
  have b := pv_mem h2 (Fin.succ 0)
  rw [Fin.cons_succ] at a b
  exact disjoint_left.1 hd (mem_compl.2 a) (mem_compl.2 b)

theorem emb_eq {I : Finset (Fin n)} (h : (Iᶜ).card = k) (w : Fin k → Fin n) (h1 : ∀ i, w i ∈ Iᶜ)
    (h2 : StrictMono w) : ⇑((Iᶜ).orderEmbOfFin h) = w := (orderEmbOfFin_unique h h1 h2).symm

/-- `⟨X, vol⟩` is one component of `X`. -/
theorem ip_pv {I : Finset (Fin n)} (h : (Iᶜ).card = k) (w : Fin k → Fin n) (h1 : ∀ i, w i ∈ Iᶜ)
    (h2 : StrictMono w) {X : Ten n k} (hX : Alt X) : ip X (perpVol I k) = X w := by
  classical
  have : ∑ _σ : Equiv.Perm (Fin k), X w = ∑ v, X v * perpVol I k v := by
    refine sum_of_injOn (fun σ => ⇑((Iᶜ).orderEmbOfFin h) ∘ σ) ?_ (by simp) ?_ ?_
    · intro σ _ τ _ e
      exact Equiv.ext fun i => ((Iᶜ).orderEmbOfFin h).injective (congrFun e i)
    · intro v _ hv
      rcases pv_cases h v with ⟨σ, rfl⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e⟩
      · exact absurd ⟨σ, by simp, rfl⟩ hv
      · rw [pv_zero hi, mul_zero]
      · rw [(pv_alt I k).eq_zero hij e, mul_zero]
    · intro σ _
      show X w = X (⇑((Iᶜ).orderEmbOfFin h) ∘ σ) * perpVol I k (⇑((Iᶜ).orderEmbOfFin h) ∘ σ)
      rw [pv_perm, hX, emb_eq h w h1 h2]
      linear_combination (-X w) * sg_mul_self σ
  unfold ip
  rw [← this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h' : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem ip_comb (X Y Z : Ten n k) (a b : ℝ) :
    ip X (fun v => a * Y v + b * Z v) = a * ip X Y + b * ip X Z := by
  have : ∑ v, X v * (a * Y v + b * Z v) = a * ∑ v, X v * Y v + b * ∑ v, X v * Z v := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  unfold ip; rw [this]; ring

theorem nsq_two {I J : Finset (Fin n)} (hIJ : I ≠ J) (hI : (Iᶜ).card = k) (hJ : (Jᶜ).card = k)
    (a b : ℝ) : nsq (fun v => a * perpVol I k v + b * perpVol J k v) = a ^ 2 + b ^ 2 := by
  have e : ∑ v, (a * perpVol I k v + b * perpVol J k v) * (a * perpVol I k v + b * perpVol J k v)
      = a ^ 2 * ∑ v, perpVol I k v * perpVol I k v + b ^ 2 * ∑ v, perpVol J k v * perpVol J k v := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by linear_combination 2 * a * b * pv_mul_ne hIJ v
  have h1 := nsq_pv hI
  have h2 := nsq_pv hJ
  unfold nsq ip at h1 h2 ⊢
  rw [e]; linear_combination a ^ 2 * h1 + b ^ 2 * h2

theorem cip_two {I J : Finset (Fin n)} (hd : Disjoint Iᶜ Jᶜ) (hI : (Iᶜ).card = m + 1 + 1)
    (hJ : (Jᶜ).card = m + 1 + 1) (a b : ℝ) (x y) :
    cip (fun v => a * perpVol I (m + 1 + 1) v + b * perpVol J (m + 1 + 1) v)
      (fun v => a * perpVol I (m + 1 + 1) v + b * perpVol J (m + 1 + 1) v) x y
      = a ^ 2 * (if x = y ∧ x ∉ I then 1 else 0) + b ^ 2 * (if x = y ∧ x ∉ J then 1 else 0) := by
  rw [← cip_pv hI, ← cip_pv hJ]
  unfold cip
  have e : ∑ v : Fin (m + 1) → Fin n,
      (a * perpVol I (m + 1 + 1) (Fin.cons x v) + b * perpVol J (m + 1 + 1) (Fin.cons x v))
      * (a * perpVol I (m + 1 + 1) (Fin.cons y v) + b * perpVol J (m + 1 + 1) (Fin.cons y v))
      = a ^ 2 * ∑ v : Fin (m + 1) → Fin n, perpVol I (m + 1 + 1) (Fin.cons x v) * perpVol I (m + 1 + 1) (Fin.cons y v)
      + b ^ 2 * ∑ v : Fin (m + 1) → Fin n, perpVol J (m + 1 + 1) (Fin.cons x v) * perpVol J (m + 1 + 1) (Fin.cons y v) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by
      linear_combination a * b * pv_cross hd x y v + a * b * pv_cross hd.symm x y v
  rw [e]; ring

theorem cip_smul (A : Ten n (m + 1)) (a : ℝ) (x y) :
    cip (fun v => a * A v) (fun v => a * A v) x y = a ^ 2 * cip A A x y := by
  unfold cip
  have e : ∑ v : Fin m → Fin n, a * A (Fin.cons x v) * (a * A (Fin.cons y v))
      = a ^ 2 * ∑ v : Fin m → Fin n, A (Fin.cons x v) * A (Fin.cons y v) := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [e]; ring

theorem nsq_smul (A : Ten n k) (a : ℝ) : nsq (fun v => a * A v) = a ^ 2 * nsq A := by
  unfold nsq ip
  have e : ∑ v, a * A v * (a * A v) = a ^ 2 * ∑ v, A v * A v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [e]; ring

/-- the number of transverse legs of a volume form -/
theorem legs_of_pv {I J : Finset (Fin n)} {v : Fin k → Fin n} (h : perpVol J k v ≠ 0) :
    (Jᶜ).card = k ∧ legs I v = (Jᶜ ∩ Iᶜ).card := by
  have hk : (Jᶜ).card = k := by by_contra e; exact h (by rw [pv_deg e]; rfl)
  refine ⟨hk, ?_⟩
  rcases pv_cases hk v with ⟨σ, rfl⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e⟩
  · rw [legs_comp, legs_enum]
  · exact absurd (pv_zero hi) h
  · exact absurd ((pv_alt J k).eq_zero hij e) h

theorem pv_wedge_zero {I J : Finset (Fin n)} (x : Fin n) (h1 : x ∉ I) (h2 : x ∉ J)
    (u : Fin (p + q) → Fin n) (hu : Function.Injective u) :
    perpVol I p (u ∘ Fin.castAdd q) * perpVol J q (u ∘ Fin.natAdd p) = 0 := by
  by_contra h
  have a1 : perpVol I p (u ∘ Fin.castAdd q) ≠ 0 := fun e => h (by rw [e, zero_mul])
  have a2 : perpVol J q (u ∘ Fin.natAdd p) ≠ 0 := fun e => h (by rw [e, mul_zero])
  obtain ⟨i, hi⟩ := mem_of_pv a1 h1
  obtain ⟨j, hj⟩ := mem_of_pv a2 h2
  have e : Fin.castAdd q i = Fin.natAdd p j := hu (hi.trans hj.symm)
  have := congrArg Fin.val e
  simp at this; omega

theorem wedge_eq_zero {A : Ten n p} {B : Ten n q} (h : ∀ u : Fin (p + q) → Fin n, Function.Injective u →
    A (u ∘ Fin.castAdd q) * B (u ∘ Fin.natAdd p) = 0) (v) : wedge A B v = 0 := by
  by_cases hv : Function.Injective v
  · unfold wedge asym
    rw [sum_eq_zero fun σ _ => ?_, mul_zero]
    exact mul_eq_zero_of_right _ (h _ (hv.comp σ.injective))
  · obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 hv
    exact (wedge_alt A B).eq_zero hij e

theorem dext_alt (f : Fin n → Fin n → Fin n → ℝ) (A : Ten n (m + 1)) : Alt (dext f A) := by
  intro v σ
  unfold dext
  rw [alt_asym]; ring

theorem wedge_two_one {A : Ten n 2} (hA : Alt A) (B : Ten n 1) (a b c : Fin n) :
    wedge A B ![a, b, c] = A ![a, b] * B ![c] - A ![a, c] * B ![b] + A ![b, c] * B ![a] := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 3, T = fun w => A (w ∘ Fin.castAdd 1) * B (w ∘ Fin.natAdd 2) := ⟨_, rfl⟩
  have s : ∀ a b c, T ![a, b, c] = A ![a, b] * B ![c] := by
    intro a b c
    rw [hT]
    exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
      (congrArg B (funext fun i => by fin_cases i; rfl))
  have h : wedge A B ![a, b, c]
      = 1 / (((2 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ)) * asym T ![a, b, c] := by rw [hT]; rfl
  have f2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have f1 : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  rw [h, asym_three, f2, f1]
  change _ * (T ![a, b, c] - T ![a, c, b] - T ![b, a, c] + T ![b, c, a] - T ![c, b, a] + T ![c, a, b]) = _
  simp only [s]
  rw [hA.two b a, hA.two c a, hA.two c b]; ring

theorem wedge_three_one {A : Ten n 3} (hA : Alt A) (B : Ten n 1) (a b c e : Fin n) :
    wedge A B ![a, b, c, e] = A ![a, b, c] * B ![e] - A ![a, b, e] * B ![c] + A ![a, c, e] * B ![b]
      - A ![b, c, e] * B ![a] := by
  obtain ⟨T, hT⟩ : ∃ T : Ten n 4, T = fun w => A (w ∘ Fin.castAdd 1) * B (w ∘ Fin.natAdd 3) := ⟨_, rfl⟩
  have s : ∀ a b c e, T ![a, b, c, e] = A ![a, b, c] * B ![e] := by
    intro a b c e
    rw [hT]
    exact congrArg₂ (· * ·) (congrArg A (funext fun i => by fin_cases i <;> rfl))
      (congrArg B (funext fun i => by fin_cases i; rfl))
  have h : wedge A B ![a, b, c, e]
      = 1 / (((3 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ)) * asym T ![a, b, c, e] := by rw [hT]; rfl
  have f3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have f1 : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  have P : ∀ x y z, A ![x, z, y] = -A ![x, y, z] ∧ A ![y, x, z] = -A ![x, y, z] ∧
      A ![y, z, x] = A ![x, y, z] ∧ A ![z, x, y] = A ![x, y, z] ∧ A ![z, y, x] = -A ![x, y, z] := by
    intro x y z
    have a1 := hA.three x y z
    have a2 := hA.three y z x
    have a3 := hA.three z x y
    have a4 := hA.three z y x
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have K : asym T ![a, b, c, e] = 6 * (A ![a, b, c] * B ![e] - A ![a, b, e] * B ![c]
      + A ![a, c, e] * B ![b] - A ![b, c, e] * B ![a]) := by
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
    simp only [s]
    obtain ⟨p1, p2, p3, p4, p5⟩ := P a b c
    obtain ⟨q1, q2, q3, q4, q5⟩ := P a b e
    obtain ⟨r1, r2, r3, r4, r5⟩ := P a c e
    obtain ⟨t1, t2, t3, t4, t5⟩ := P b c e
    rw [p1, p2, p3, p4, p5, q1, q2, q3, q4, q5, r1, r2, r3, r4, r5, t1, t2, t3, t4, t5]
    ring
  rw [h, K, f3, f1]; ring

/-- Two forms are equal if they agree on ordered indices. -/
theorem ext_sorted {A B : Ten n k} (hA : Alt A) (hB : Alt B)
    (h : ∀ v : Fin k → Fin n, StrictMono v → A v = B v) (v) : A v = B v := by
  by_cases hv : Function.Injective v
  · obtain ⟨w, hw, σ, rfl⟩ : ∃ w : Fin k → Fin n, StrictMono w ∧ ∃ σ : Equiv.Perm (Fin k), v = w ∘ σ := by
      have hc : (((univ.image v)ᶜ)ᶜ).card = k := by
        rw [compl_compl, card_image_of_injective _ hv]; simp
      rcases pv_cases hc v with ⟨σ, hσ⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e⟩
      · exact ⟨_, OrderEmbedding.strictMono _, σ, hσ⟩
      · exact absurd (mem_image_of_mem v (mem_univ i)) (mem_compl.1 hi)
      · exact absurd (hv e) hij
    rw [hA, hB, h w hw]
  · obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 hv
    rw [hA.eq_zero hij e, hB.eq_zero hij e]

theorem sorted4 : ∀ a b c e : Fin 6, a < b → b < c → c < e →
    (a, b, c, e) ∈ [((0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6)), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 4),
      (0, 1, 3, 5), (0, 1, 4, 5), (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 5), (0, 3, 4, 5), (1, 2, 3, 4),
      (1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)] := by decide +kernel

theorem ext_four {A B : Ten 6 4} (hA : Alt A) (hB : Alt B)
    (h : ∀ a b c e : Fin 6, (a, b, c, e) ∈ [((0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6)), (0, 1, 2, 4),
      (0, 1, 2, 5), (0, 1, 3, 4), (0, 1, 3, 5), (0, 1, 4, 5), (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 5),
      (0, 3, 4, 5), (1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)] →
      A ![a, b, c, e] = B ![a, b, c, e]) (v) : A v = B v := by
  refine ext_sorted hA hB (fun v hv => ?_) v
  have e : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact h _ _ _ _ (sorted4 _ _ _ _ (hv (by decide)) (hv (by decide)) (hv (by decide)))

/-! Components of volume forms of degree 1, 2, 3. -/

/-- `e^i(e_x)` -/
def dl (i x : Fin n) : ℝ := if i = x then 1 else 0

theorem pv_one {I : Finset (Fin n)} (i : Fin n) (h : (Iᶜ).card = 1) (h1 : i ∈ Iᶜ) (x : Fin n) :
    perpVol I 1 ![x] = dl i x := by
  have h3 := emb_eq h ![i] (by intro l; fin_cases l; exact h1) (Subsingleton.strictMono _)
  unfold perpVol dl
  rw [dif_pos h, Matrix.det_fin_one, h3]; rfl

theorem pv_two {I : Finset (Fin n)} (i j : Fin n) (h : (Iᶜ).card = 2) (h1 : ∀ l, ![i, j] l ∈ Iᶜ)
    (h2 : StrictMono ![i, j]) (x y : Fin n) :
    perpVol I 2 ![x, y] = dl i x * dl j y - dl i y * dl j x := by
  have h3 := emb_eq h ![i, j] h1 h2
  unfold perpVol dl
  rw [dif_pos h, Matrix.det_fin_two, h3]; rfl

theorem pv_three {I : Finset (Fin n)} (i j l : Fin n) (h : (Iᶜ).card = 3) (h1 : ∀ r, ![i, j, l] r ∈ Iᶜ)
    (h2 : StrictMono ![i, j, l]) (x y z : Fin n) :
    perpVol I 3 ![x, y, z] = dl i x * dl j y * dl l z - dl i x * dl j z * dl l y
      - dl i y * dl j x * dl l z + dl i y * dl j z * dl l x + dl i z * dl j x * dl l y
      - dl i z * dl j y * dl l x := by
  have h3 := emb_eq h ![i, j, l] h1 h2
  unfold perpVol dl
  rw [dif_pos h, Matrix.det_fin_three, h3]; rfl

end QGdSEx
