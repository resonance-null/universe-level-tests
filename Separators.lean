import Regions

/-! Explicit term pairs force every clause of Hits. -/
namespace LevelTests
variable {n d : Nat} {t : List (Point n)}

def outside (s : Mask n) := (List.finRange n).filter (fun j => !(s j))
def others (i : Fin n) := (List.finRange n).filter (fun j => j != i)
def inside (s : Mask n) := (List.finRange n).filter s

theorem outside_zero (s : Mask n) (x : Point n) :
    eval x (joinVars (outside s)) = 0 ↔ ∀ j, s j = false → x j = 0 := by
  rw [← Nat.le_zero, join_le]
  simp [outside]

theorem support_iff (s : Mask n) (x : Point n) :
    support x = s ↔ (∀ j, s j = false → x j = 0) ∧ (∀ j, s j = true → x j ≠ 0) := by
  constructor
  · intro h
    subst s
    simp [support]
  · rintro ⟨neg, pos⟩
    funext j
    cases e : s j with
    | false => simp [support, neg j e]
    | true => simp [support, pos j e]

theorem others_lt (x : Point n) (i : Fin n) :
    eval x (joinVars (others i)) + d < x i ↔ Peak d i x := by
  have le : ∀ b, eval x (joinVars (others i)) ≤ b ↔ ∀ j, j ≠ i → x j ≤ b := by
    intro b
    rw [join_le]
    simp [others]
  constructor
  · intro h
    refine ⟨by omega, fun j ne => ?_⟩
    have := (le _).mp (Nat.le_refl _) j ne
    omega
  · rintro ⟨gt, big⟩
    have : eval x (joinVars (others i)) ≤ x i - d - 1 :=
      (le _).mpr fun j ne => by have := big j ne; omega
    omega

def floorTerm (d : Nat) (s : Mask n) (i : Fin n) : Expr n :=
  .max (raiseBy (joinVars (others i)) d) (.imax (.var i) (joinVars (outside s)))

def liftTerm (s : Mask n) (i : Fin n) : Expr n :=
  gateVars (.var i) ((others i).filter s)

theorem peak_pair (x : Point n) (s : Mask n) (i : Fin n) :
    eval x (floorTerm d s i) < eval x (liftTerm s i) ↔ support x = s ∧ Peak d i x := by
  have bound : ∀ j ∈ (others i).filter s, x j ≤ eval x (floorTerm d s i) := by
    intro j h
    have le := (join_le x (others i) _).mp (Nat.le_refl _) j (List.mem_filter.mp h).1
    simp only [floorTerm, eval, eval_raiseBy]
    omega
  unfold liftTerm
  rw [gate_gt _ _ _ _ bound]
  have lt : eval x (floorTerm d s i) < eval x (.var i) ↔
      Peak d i x ∧ (∀ j, s j = false → x j = 0) := by
    rw [← others_lt, ← outside_zero]
    by_cases hz : eval x (joinVars (outside s)) = 0 <;>
      simp [floorTerm, eval, eval_raiseBy, hz] <;> omega
  rw [lt, support_iff]
  simp only [others, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, and_imp]
  constructor
  · rintro ⟨⟨peak, neg⟩, pos⟩
    refine ⟨⟨neg, fun j sj => ?_⟩, peak⟩
    by_cases ji : j = i
    · subst j
      have := peak.1
      omega
    · exact pos j ji sj
  · rintro ⟨⟨neg, pos⟩, peak⟩
    exact ⟨⟨peak, neg⟩, fun j _ sj => pos j sj⟩

def num (n k : Nat) : Expr n := raiseBy .zero k

@[simp] theorem eval_num (x : Point n) (k : Nat) : eval x (num n k) = k := by
  simp [num, eval_raiseBy, eval]

@[simp] theorem depth_num (n k : Nat) : depth (num n k) = k := by
  simp [num, depth_raiseBy, depth]

def baseFloor (s : Mask n) : Expr n :=
  .max (.max (num n 1) (joinVars (List.finRange n))) (.imax (num n 2) (joinVars (outside s)))

theorem base_pair (x : Point n) (s : Mask n) :
    eval x (baseFloor s) < eval x (gateVars (num n 2) (inside s)) ↔ x = base s := by
  have all := (join_le x (List.finRange n) _).mp (Nat.le_refl _)
  have bound : ∀ j ∈ inside s, x j ≤ eval x (baseFloor s) := by
    intro j _
    have := all j (List.mem_finRange j)
    simp only [baseFloor, eval]
    omega
  have lt : eval x (baseFloor s) < 2 ↔
      (∀ j, x j ≤ 1) ∧ (∀ j, s j = false → x j = 0) := by
    have le : eval x (joinVars (List.finRange n)) ≤ 1 ↔ ∀ j, x j ≤ 1 := by
      rw [join_le]
      simp
    rw [← le, ← outside_zero]
    by_cases hz : eval x (joinVars (outside s)) = 0 <;>
      simp [baseFloor, eval, hz] <;> omega
  rw [gate_gt _ _ _ _ bound, eval_num, lt]
  simp only [inside, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨⟨le, neg⟩, pos⟩
    funext j
    have := le j
    cases h : s j with
    | false => simp [base, h, neg j h]
    | true =>
      have := pos j h
      simp [base, h]
      omega
  · intro he
    subst x
    simp [base]
    all_goals intro j; split <;> decide

theorem must_hit (h : Complete d t) (f g : Expr n) (hf : depth f ≤ d) (hg : depth g ≤ d)
    (w : Point n) (hw : eval w f < eval w g) : ∃ x ∈ t, eval x f < eval x g := by
  apply Classical.byContradiction
  intro missing
  have sameValues : ∀ x ∈ t, eval x f = eval x (.max f g) := by
    intro x hx
    have le := Nat.le_of_not_gt (fun lt => missing ⟨x, hx, lt⟩)
    exact (Nat.max_eq_left le).symm
  have := h f (.max f g) hf (by simp only [depth]; omega) sameValues w
  simp only [eval] at this
  omega

def sample (d : Nat) (s : Mask n) (i : Fin n) : Point n :=
  fun j => if j = i then d + 2 else base s j

theorem sample_hits (s : Mask n) (i : Fin n) (hi : s i = true) :
    support (sample d s i) = s ∧ Peak d i (sample d s i) := by
  constructor
  · funext j
    by_cases e : j = i
    · subst j; simp [support, sample, hi]
    · simpa [support, sample, e] using congrFun (support_base s) j
  · refine ⟨by simp [sample], fun j ne => ?_⟩
    simp [sample, ne, base]
    split <;> omega

theorem hits_necessary (h : Complete d t) : Hits d t := by
  refine ⟨?_, ?_, ?_⟩
  · intro s i hi
    obtain ⟨x, mem, diff⟩ := must_hit h (floorTerm d s i) (liftTerm s i)
      (by simp [floorTerm, depth, depth_raiseBy]) (by simp [liftTerm, depth])
      (sample d s i) ((peak_pair _ _ _).mpr (sample_hits s i hi))
    exact ⟨x, mem, (peak_pair _ _ _).mp diff⟩
  · intro hd
    have eq : eval (fun _ : Fin n => 0) (joinVars (List.finRange n)) ≤ 0 :=
      (join_le _ _ _).mpr fun _ _ => Nat.le_refl _
    obtain ⟨x, mem, diff⟩ := must_hit h (joinVars (List.finRange n)) (num n 1)
      (by simp) (by simp [hd]) (fun _ => 0) (by rw [eval_num]; omega)
    rw [eval_num] at diff
    have e : x = (fun _ => 0) := by
      funext j
      exact Nat.eq_zero_of_le_zero ((join_le x (List.finRange n) 0).mp
        (by omega) j (List.mem_finRange j))
    exact e ▸ mem
  · intro hd s
    obtain ⟨x, mem, diff⟩ := must_hit h (baseFloor s) (gateVars (num n 2) (inside s))
      (by simp [baseFloor, depth]; omega) (by simpa using hd)
      (base s) ((base_pair _ _).mpr rfl)
    exact (base_pair x s).mp diff ▸ mem

theorem characterization : Complete d t ↔ Hits d t :=
  ⟨hits_necessary, hits_suffice⟩

end LevelTests
