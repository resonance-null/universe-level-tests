import UniverseSparseWitness

/-! A universal test suite must hit each of a small number of disjoint regions.
This file proves sufficiency and the lemmas for building separating pairs. -/

namespace LevelTests

abbrev Point (n : Nat) := Fin n → Nat
abbrev Mask (n : Nat) := Fin n → Bool
abbrev Expr (n : Nat) := LevelExpr (Fin n)

variable {n : Nat}

def support (x : Point n) : Mask n := fun i => decide (x i ≠ 0)
def base (s : Mask n) : Point n := fun i => if s i then 1 else 0
def Peak (d : Nat) (i : Fin n) (x : Point n) : Prop :=
  d < x i ∧ ∀ j, j ≠ i → x j + d < x i

def Complete (d : Nat) (t : List (Point n)) : Prop :=
  ∀ a b : Expr n, depth a ≤ d → depth b ≤ d →
    (∀ x ∈ t, eval x a = eval x b) → ∀ x, eval x a = eval x b

def Hits (d : Nat) (t : List (Point n)) : Prop :=
  (∀ (s : Mask n) (i : Fin n), s i = true →
    ∃ x ∈ t, support x = s ∧ Peak d i x) ∧
  (d = 1 → (fun _ => 0) ∈ t) ∧
  (2 ≤ d → ∀ s : Mask n, base s ∈ t)

theorem support_base (s : Mask n) : support (base s) = s := by
  funext i
  simp only [support, base]
  by_cases h : s i = true <;> simp [h]

theorem same {x y : Point n} (h : support x = support y) : SameSupport x y := by
  intro i
  have p := congrFun h i
  simp [support] at p
  omega

theorem base_support (x : Point n) : base (support x) = supportBase x := by
  funext i
  by_cases h : x i = 0 <;> simp [base, support, supportBase, h]

variable {d : Nat} {t : List (Point n)}

private theorem see_constant (h : Hits d t) (a b : Expr n) (ha : depth a ≤ d)
    (x : Point n) (strict : eval x b < eval x a) (small : eval x a ≤ depth a)
    (lower : ∀ y, SameSupport x y → eval x a ≤ eval y a) :
    ∃ y ∈ t, eval y b < eval y a := by
  by_cases hi : 2 ≤ d
  · have m := h.2.2 hi (support x)
    have lo := lower _ (same (support_base (support x)).symm)
    have le : ∀ i, base (support x) i ≤ x i := by
      rw [base_support]
      intro i
      unfold supportBase
      split <;> omega
    exact ⟨_, m, Nat.lt_of_le_of_lt (monotone b le) (by omega)⟩
  have one : d = 1 := by omega
  by_cases active : ∃ i, x i ≠ 0
  · obtain ⟨i, pos⟩ := active
    obtain ⟨y, mem, hs, _⟩ := h.1 (support x) i (by simp [support, pos])
    have lo := lower y (same hs.symm)
    have z := (zero_depends_on_support b (same hs.symm)).mp (by omega)
    exact ⟨y, mem, by omega⟩
  · have zero : x = (fun _ => 0) := by
      funext i
      exact Decidable.byContradiction fun ne => active ⟨i, ne⟩
    exact ⟨x, zero.symm ▸ h.2.1 one, strict⟩

private theorem detect (h : Hits d t) (a b : Expr n) (ha : depth a ≤ d)
    (hb : depth b ≤ d) (x : Point n) (strict : eval x b < eval x a) :
    ∃ y ∈ t, eval y b < eval y a := by
  obtain ⟨src, k, hk, atX, lower⟩ := dominant_atom a x
  cases src with
  | none =>
    simp [atom] at atX lower
    exact see_constant h a b ha x strict (by omega) (by rw [atX]; exact lower)
  | some i =>
    simp only [atom] at atX lower
    by_cases zero : x i = 0
    · apply see_constant h a b ha x strict (by omega)
      intro y sy
      have := lower y sy
      omega
    obtain ⟨y, mem, hy, big, dom⟩ := h.1 (support x) i (by simp [support, zero])
    refine ⟨y, mem, ?_⟩
    have low := lower y (same hy.symm)
    obtain ⟨other, l, hl, atY, back⟩ := dominant_atom b y
    cases other with
    | none => simp [atom] at atY; omega
    | some j =>
      simp only [atom] at atY back
      by_cases ji : j = i
      · subst j
        have := back x (same hy)
        omega
      · have := dom j ji
        omega

theorem hits_suffice (h : Hits d t) : Complete d t := by
  intro a b ha hb agree x
  rcases Nat.lt_trichotomy (eval x a) (eval x b) with lt | eq | gt
  · obtain ⟨y, mem, bad⟩ := detect h b a hb ha x lt
    exact False.elim ((Nat.ne_of_lt bad) (agree y mem))
  · exact eq
  · obtain ⟨y, mem, bad⟩ := detect h a b ha hb x gt
    exact False.elim ((Nat.ne_of_lt bad) (agree y mem).symm)

def joinVars : List (Fin n) → Expr n
  | [] => .zero
  | i :: is => .max (.var i) (joinVars is)

def gateVars (z : Expr n) : List (Fin n) → Expr n
  | [] => z
  | i :: is => .imax (gateVars z is) (.var i)

@[simp] theorem join_depth (is : List (Fin n)) : depth (joinVars is) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [joinVars, depth, ih]

@[simp] theorem gate_depth (z : Expr n) (is : List (Fin n)) :
    depth (gateVars z is) = depth z := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [gateVars, depth, ih]

theorem join_le (x : Point n) (is : List (Fin n)) (b : Nat) :
    eval x (joinVars is) ≤ b ↔ ∀ i ∈ is, x i ≤ b := by
  induction is with
  | nil => simp [joinVars, eval]
  | cons i is ih => simp [joinVars, eval, Nat.max_le, ih]

theorem gate_gt (x : Point n) (z : Expr n) (is : List (Fin n)) (b : Nat)
    (bound : ∀ j ∈ is, x j ≤ b) :
    b < eval x (gateVars z is) ↔ b < eval x z ∧ ∀ j ∈ is, x j ≠ 0 := by
  induction is with
  | nil => simp [gateVars]
  | cons i is ih =>
    have head := bound i (by simp)
    have tail := ih (fun j hj => bound j (by simp [hj]))
    simp only [gateVars, eval, List.forall_mem_cons]
    by_cases zero : x i = 0
    · simp [zero]
    · simp only [zero, ↓reduceIte]
      rw [show (b < max (eval x (gateVars z is)) (x i)) ↔
          b < eval x (gateVars z is) by omega, tail]
      simp [zero]

end LevelTests
