import Init

namespace LevelTests

inductive LevelExpr (ι : Type) where
  | zero
  | var (i : ι)
  | succ (sub : LevelExpr ι)
  | max (left right : LevelExpr ι)
  | imax (left right : LevelExpr ι)

variable {ι : Type}

def eval (ρ : ι → Nat) : LevelExpr ι → Nat
  | .zero => 0
  | .var i => ρ i
  | .succ e => eval ρ e + 1
  | .max a b => max (eval ρ a) (eval ρ b)
  | .imax a b => if eval ρ b = 0 then 0 else max (eval ρ a) (eval ρ b)

def depth : LevelExpr ι → Nat
  | .zero | .var _ => 0
  | .succ e => depth e + 1
  | .max a b | .imax a b => max (depth a) (depth b)

def SameSupport (ρ σ : ι → Nat) : Prop :=
  ∀ i, ρ i = 0 ↔ σ i = 0

theorem zero_depends_on_support (e : LevelExpr ι) {ρ σ : ι → Nat}
    (h : SameSupport ρ σ) : eval ρ e = 0 ↔ eval σ e = 0 := by
  induction e with
  | zero => simp [eval]
  | var i => exact h i
  | succ e => simp [eval]
  | max a b ha hb =>
    simp only [eval]
    omega
  | imax a b ha hb =>
    simp only [eval]
    split <;> split <;> omega

theorem monotone (e : LevelExpr ι) {ρ σ : ι → Nat}
    (h : ∀ i, ρ i ≤ σ i) : eval ρ e ≤ eval σ e := by
  induction e with
  | zero => simp [eval]
  | var i => exact h i
  | succ e ih =>
    simp only [eval]
    omega
  | max a b ha hb =>
    simp only [eval]
    omega
  | imax a b ha hb =>
    simp only [eval]
    split <;> split <;> omega

def atom (ρ : ι → Nat) : Option ι → Nat
  | none => 0
  | some i => ρ i

def DominantAtom (ρ : ι → Nat) (e : LevelExpr ι) : Prop :=
  ∃ (source : Option ι) (offset : Nat),
    offset ≤ depth e ∧ eval ρ e = atom ρ source + offset ∧
      ∀ σ, SameSupport ρ σ → atom σ source + offset ≤ eval σ e

private theorem dominant_of_max {ρ : ι → Nat} {e a b : LevelExpr ι}
    (boundA : depth a ≤ depth e) (boundB : depth b ≤ depth e)
    (atPoint : eval ρ e = max (eval ρ a) (eval ρ b))
    (onSupport : ∀ σ, SameSupport ρ σ → eval σ e = max (eval σ a) (eval σ b))
    (left : DominantAtom ρ a) (right : DominantAtom ρ b) :
    DominantAtom ρ e := by
  by_cases order : eval ρ a ≤ eval ρ b
  · obtain ⟨source, offset, bound, equal, lower⟩ := right
    refine ⟨source, offset, by omega, by omega, ?_⟩
    intro σ support
    have lowerHere := lower σ support
    have equalHere := onSupport σ support
    omega
  · obtain ⟨source, offset, bound, equal, lower⟩ := left
    refine ⟨source, offset, by omega, by omega, ?_⟩
    intro σ support
    have lowerHere := lower σ support
    have equalHere := onSupport σ support
    omega

theorem dominant_atom (e : LevelExpr ι) (ρ : ι → Nat) : DominantAtom ρ e := by
  induction e with
  | zero => exact ⟨none, 0, Nat.le_refl _, rfl, fun _ _ => Nat.le_refl _⟩
  | var i => exact ⟨some i, 0, Nat.le_refl _, by simp [atom, eval], fun _ _ => by simp [atom, eval]⟩
  | succ e ih =>
    obtain ⟨source, offset, bound, equal, lower⟩ := ih
    refine ⟨source, offset + 1, by simp only [depth]; omega, by simp [eval, equal, Nat.add_assoc], ?_⟩
    intro σ support
    simpa [eval, Nat.add_assoc] using Nat.add_le_add_right (lower σ support) 1
  | max a b ha hb =>
    exact dominant_of_max (Nat.le_max_left ..) (Nat.le_max_right ..) rfl
      (fun _ _ => rfl) ha hb
  | imax a b ha hb =>
    by_cases zero : eval ρ b = 0
    · refine ⟨none, 0, Nat.zero_le _, by simp [eval, zero, atom], ?_⟩
      intro σ _
      exact Nat.zero_le _
    · refine dominant_of_max (Nat.le_max_left ..) (Nat.le_max_right ..)
        (by simp [eval, zero]) ?_ ha hb
      intro σ support
      have nonzero : eval σ b ≠ 0 := fun h =>
        zero ((zero_depends_on_support b support).mpr h)
      simp [eval, nonzero]

def supportBase (ρ : ι → Nat) (i : ι) : Nat := if ρ i = 0 then 0 else 1

def spike [DecidableEq ι] (ρ : ι → Nat) (i : ι) (high : Nat) (j : ι) : Nat :=
  if j = i then high else supportBase ρ j

theorem sparse_counterexample [DecidableEq ι] (left right : LevelExpr ι) (ρ : ι → Nat)
    (high : Nat) (large : depth right + 1 < high)
    (strict : eval ρ right < eval ρ left) :
    eval (supportBase ρ) right < eval (supportBase ρ) left ∨
      ∃ i, ρ i ≠ 0 ∧ eval (spike ρ i high) right < eval (spike ρ i high) left := by
  have baseSupport : SameSupport ρ (supportBase ρ) := by
    intro i
    by_cases h : ρ i = 0 <;> simp [supportBase, h]
  have baseLE : ∀ i, supportBase ρ i ≤ ρ i := by
    intro i
    unfold supportBase
    split <;> omega
  have rightBase := monotone right baseLE
  obtain ⟨source, offset, _, equal, lower⟩ := dominant_atom left ρ
  cases source with
  | none =>
    left
    have w := lower (supportBase ρ) baseSupport
    simp only [atom] at equal w
    omega
  | some i =>
    by_cases zero : ρ i = 0
    · left
      have w := lower (supportBase ρ) baseSupport
      simp [atom, supportBase, zero] at equal w
      omega
    · right
      refine ⟨i, zero, ?_⟩
      have spikeSupport : SameSupport ρ (spike ρ i high) := by
        intro j
        by_cases same : j = i
        · subst j
          have highNZ : high ≠ 0 := by omega
          simp [spike, zero, highNZ]
        · simpa [spike, same] using baseSupport j
      have out := lower (spike ρ i high) spikeSupport
      have selfSupport : SameSupport (spike ρ i high) ρ := fun j => (spikeSupport j).symm
      obtain ⟨other, shift, bound, atSpike, onSupport⟩ := dominant_atom right (spike ρ i high)
      simp [atom, spike] at out
      cases other with
      | none =>
        simp only [atom, Nat.zero_add] at atSpike
        omega
      | some j =>
        by_cases same : j = i
        · subst j
          have atOriginal := onSupport ρ selfSupport
          simp [atom, spike] at equal atOriginal atSpike
          omega
        · have atMostOne : spike ρ i high j ≤ 1 := by
            simp only [spike, ite_eq_right same, supportBase]
            split <;> omega
          simp only [atom] at atSpike
          omega

theorem sparse_equivalence [DecidableEq ι] (left right : LevelExpr ι) (high : Nat)
    (large : max (depth left) (depth right) + 1 < high) :
    (∀ ρ, eval ρ left = eval ρ right) ↔
      ∀ ρ, eval (supportBase ρ) left = eval (supportBase ρ) right ∧
        ∀ i, ρ i ≠ 0 → eval (spike ρ i high) left = eval (spike ρ i high) right := by
  constructor
  · intro equality ρ
    exact ⟨equality _, fun i _ => equality _⟩
  · intro tests ρ
    obtain ⟨base, raised⟩ := tests ρ
    by_cases equality : eval ρ left = eval ρ right
    · exact equality
    · rcases Nat.lt_or_gt_of_ne equality with lt | gt
      · rcases sparse_counterexample right left ρ high (by omega) lt with clash | ⟨i, nz, clash⟩
        · omega
        · have same := raised i nz
          omega
      · rcases sparse_counterexample left right ρ high (by omega) gt with clash | ⟨i, nz, clash⟩
        · omega
        · have same := raised i nz
          omega

def raiseBy (e : LevelExpr ι) : Nat → LevelExpr ι
  | 0 => e
  | k + 1 => .succ (raiseBy e k)

theorem eval_raiseBy (e : LevelExpr ι) (ρ : ι → Nat) (k : Nat) :
    eval ρ (raiseBy e k) = eval ρ e + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [raiseBy, eval, ih, Nat.add_assoc]

theorem depth_raiseBy (e : LevelExpr ι) (k : Nat) :
    depth (raiseBy e k) = depth e + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [raiseBy, depth, ih, Nat.add_assoc]

def sharpRight (d : Nat) : LevelExpr Bool := raiseBy (.var true) d

def sharpLeft (d : Nat) : LevelExpr Bool :=
  .max (.imax (.var false) (.var true)) (sharpRight d)

theorem sharp_bound (d : Nat) :
    depth (sharpLeft d) = d ∧ depth (sharpRight d) = d ∧
      (∀ ρ, (∀ i, ρ i ≤ d + 1) → eval ρ (sharpLeft d) = eval ρ (sharpRight d)) ∧
      (∃ ρ, (∀ i, ρ i ≤ d + 2) ∧ eval ρ (sharpLeft d) ≠ eval ρ (sharpRight d)) := by
  refine ⟨by simp [sharpLeft, sharpRight, depth, depth_raiseBy],
    by simp [sharpRight, depth_raiseBy, depth], ?_, ?_⟩
  · intro ρ bound
    have xBound := bound false
    simp only [sharpLeft, sharpRight, eval_raiseBy, eval]
    by_cases h : ρ true = 0 <;> simp [h] <;> omega
  · let ρ (i : Bool) : Nat := if i then 1 else d + 2
    refine ⟨ρ, ?_, ?_⟩
    · intro i
      cases i <;> simp [ρ] <;> omega
    · simp [sharpLeft, sharpRight, eval_raiseBy, eval, ρ]
      omega

theorem succ_imax_identity (a b : LevelExpr ι) (ρ : ι → Nat) :
    eval ρ (.succ (.imax a b)) =
      eval ρ (.max (.succ b) (.imax (.succ a) b)) := by
  simp only [eval]
  split <;> omega

theorem imax_eq_max_iff (a b : LevelExpr ι) (ρ : ι → Nat) :
    eval ρ (.imax a b) = eval ρ (.max a b) ↔
      (eval ρ b = 0 → eval ρ a = 0) := by
  by_cases zero : eval ρ b = 0
  · simp [eval, zero, eq_comm]
  · simp [eval, zero]

end LevelTests

#print axioms LevelTests.sparse_equivalence
#print axioms LevelTests.sharp_bound
#print axioms LevelTests.succ_imax_identity
#print axioms LevelTests.imax_eq_max_iff
