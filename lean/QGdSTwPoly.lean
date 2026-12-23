import QGdSToForm

/-! # Quadratic polynomials with integer coefficients, evaluated by the kernel

An entry `(c, i)` stands for `c * y i`, a monomial `(c, i, j)` for `c * y i * y j`; `y 0 = 1`. `chk D E l` decides that `D` times the
polynomial `l` is an integer combination of the polynomials in `E`; the coefficient of each polynomial of `E` is read off at its pivot. -/

namespace QGdSTw
open Finset QGdSTo

abbrev Ent := ℤ × ℕ
abbrev Mon := List (ℤ × ℕ × ℕ)

/-- value of an entry -/
noncomputable def val (y : ℕ → ℝ) (e : Ent) : ℝ := (e.1 : ℝ) * y e.2
/-- value of a polynomial -/
noncomputable def ev (y : ℕ → ℝ) (l : Mon) : ℝ := (l.map fun m => (m.1 : ℝ) * y m.2.1 * y m.2.2).sum
/-- product of a number and two entries -/
def pr (a : ℤ) (e e' : Ent) : ℤ × ℕ × ℕ := (a * e.1 * e'.1, e.2, e'.2)
/-- multiple of an entry -/
def scE (s : ℤ) (e : Ent) : Ent := (s * e.1, e.2)
def one : Ent := (1, 0)

/-- concatenation over `Fin n` -/
def big : (n : ℕ) → (Fin n → Mon) → Mon
  | 0, _ => []
  | n + 1, g => g 0 ++ big n (fun i => g i.succ)

/-- add a monomial -/
def ins (c : ℤ) (i j : ℕ) : Mon → Mon
  | [] => [(c, i, j)]
  | m :: t => if (Nat.beq m.2.1 i && Nat.beq m.2.2 j) = true then (m.1 + c, i, j) :: t else m :: ins c i j t

/-- collect equal monomials -/
def nf : Mon → Mon
  | [] => []
  | m :: t => if m.1 = 0 then nf t else
    if m.2.1 ≤ m.2.2 then ins m.1 m.2.1 m.2.2 (nf t) else ins m.1 m.2.2 m.2.1 (nf t)

/-- coefficient of a monomial in a collected polynomial -/
def co (i j : ℕ) : Mon → ℤ
  | [] => 0
  | m :: t => if (Nat.beq m.2.1 i && Nat.beq m.2.2 j) = true then m.1 else co i j t

/-- multiple of a polynomial -/
def sc (a : ℤ) (l : Mon) : Mon := l.map fun m => (a * m.1, m.2)

/-- `r - ∑ (coefficient of r at the pivot of e) * e` -/
def red (r : Mon) : List ((ℕ × ℕ) × Mon) → Mon → Mon
  | [], t => t
  | e :: E, t => red r E (if co e.1.1 e.1.2 r = 0 then t else sc (-co e.1.1 e.1.2 r) e.2 ++ t)

def chk (D : ℤ) (E : List ((ℕ × ℕ) × Mon)) (l : Mon) : Bool :=
  (nf (red (nf l) E (sc D (nf l)))).all fun m => m.1 == 0

variable (y : ℕ → ℝ)

@[simp] theorem ev_nil : ev y [] = 0 := rfl
theorem ev_cons (m) (l : Mon) : ev y (m :: l) = (m.1 : ℝ) * y m.2.1 * y m.2.2 + ev y l := by simp [ev]
theorem ev_pr (a e e') (l : Mon) : ev y (pr a e e' :: l) = (a : ℝ) * (val y e * val y e') + ev y l := by
  rw [ev_cons]; unfold pr val; push_cast; ring
theorem ev_app (l l' : Mon) : ev y (l ++ l') = ev y l + ev y l' := by simp [ev]
theorem ev_big : ∀ (n : ℕ) (g : Fin n → Mon), ev y (big n g) = ∑ i, ev y (g i)
  | 0, _ => by simp [big]
  | n + 1, g => by rw [big, ev_app, ev_big n, Fin.sum_univ_succ]
theorem val_scE (s : ℤ) (e : Ent) : val y (scE s e) = (s : ℝ) * val y e := by unfold val scE; push_cast; ring
theorem val_one (h : y 0 = 1) : val y one = 1 := by unfold val one; simp [h]

theorem ev_ins (c i j) : ∀ l : Mon, ev y (ins c i j l) = (c : ℝ) * y i * y j + ev y l
  | [] => by simp [ins, ev]
  | m :: t => by
    unfold ins
    split_ifs with h
    · rw [Bool.and_eq_true] at h
      have h1 : m.2.1 = i := Nat.eq_of_beq_eq_true h.1
      have h2 : m.2.2 = j := Nat.eq_of_beq_eq_true h.2
      rw [ev_cons, ev_cons, h1, h2]; push_cast; ring
    · rw [ev_cons, ev_cons, ev_ins c i j t]; ring

theorem ev_nf : ∀ l : Mon, ev y (nf l) = ev y l
  | [] => rfl
  | m :: t => by
    unfold nf
    split_ifs with h h'
    · rw [ev_nf t, ev_cons, h]; simp
    · rw [ev_ins, ev_nf t, ev_cons]
    · rw [ev_ins, ev_nf t, ev_cons]; ring

theorem ev_sc (a : ℤ) (l : Mon) : ev y (sc a l) = (a : ℝ) * ev y l := by
  unfold ev sc
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp]; push_cast; ring

theorem ev_red (r : Mon) : ∀ (E : List ((ℕ × ℕ) × Mon)) (t : Mon), (∀ e ∈ E, ev y e.2 = 0) → ev y (red r E t) = ev y t
  | [], _, _ => rfl
  | e :: E, t, h => by
    unfold red
    rw [ev_red r E _ fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    split_ifs
    · rfl
    · rw [ev_app, ev_sc, h e List.mem_cons_self]; ring

/-- **Soundness.** -/
theorem chk_sound {D : ℤ} (hD : D ≠ 0) {E : List ((ℕ × ℕ) × Mon)} (hE : ∀ e ∈ E, ev y e.2 = 0) {l : Mon}
    (h : chk D E l = true) : ev y l = 0 := by
  have h1 : ev y (nf (red (nf l) E (sc D (nf l)))) = 0 := by
    unfold ev
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    have := List.all_eq_true.1 h m hm
    have : m.1 = 0 := by simpa using this
    rw [this]; simp
  rw [ev_nf, ev_red y _ _ _ hE, ev_sc, ev_nf] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hD)

/-! ## Tables of ordered components -/

/-- look up a component -/
def look : List (ℕ × Ent) → ℕ → Ent
  | [], _ => (0, 0)
  | e :: t, m => if Nat.beq e.1 m = true then e.2 else look t m

def E1 (L : List (ℕ × Ent)) (a : Fin 6) : Ent := look L (2 ^ (a : ℕ))
def E2 (L : List (ℕ × Ent)) (a b : Fin 6) : Ent := scE (s2 a b) (look L (2 ^ (a : ℕ) + 2 ^ (b : ℕ)))
def E3 (L : List (ℕ × Ent)) (a b d : Fin 6) : Ent :=
  scE (s2 a b * s2 a d * s2 b d) (look L (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ)))
def E5 (L : List (ℕ × Ent)) (a b d e g : Fin 6) : Ent :=
  scE (s2 a b * s2 a d * s2 a e * s2 a g * (s2 b d * s2 b e * s2 b g) * (s2 d e * s2 d g) * s2 e g)
    (look L (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (g : ℕ)))

end QGdSTw
#print axioms QGdSTw.chk_sound
