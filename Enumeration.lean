import Regions

/-! Count support masks and masks with a distinguished positive coordinate.
Prepending one bit either preserves an old mark or introduces a fresh mark. -/
namespace LevelTests
abbrev Mark (n : Nat) := Mask n × Fin n
variable {n : Nat}

def push (b : Bool) (s : Mask n) : Mask (n+1) :=
  Fin.cases b (fun j => s j)

@[simp] theorem push_zero (b : Bool) (s : Mask n) : push b s 0 = b := rfl
@[simp] theorem push_succ (b : Bool) (s : Mask n) (i : Fin n) :
    push b s i.succ = s i := by simp [push]

theorem split_mask (s : Mask (n+1)) :
    push (s 0) (fun j => s j.succ) = s := by
  funext i
  cases i using Fin.cases <;> simp

theorem push_cancel {b c : Bool} {s t : Mask n} (e : push b s = push c t) :
    b = c ∧ s = t := by
  exact ⟨congrFun e 0, funext fun j => by simpa using congrFun e j.succ⟩

private theorem unique_map {α β : Type} (f : α → β) (inj : ∀ a b, f a = f b → a = b)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun a b ne eq => ne (inj a b eq)) h

private theorem no_overlap {α β γ : Type} {xs : List α} {ys : List β}
    (f : α → γ) (g : β → γ) (disjoint : ∀ a b, f a ≠ g b) :
    ∀ x ∈ xs.map f, ∀ y ∈ ys.map g, x ≠ y := by
  intro x hx y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  exact disjoint a b

def masks : (n : Nat) → List (Mask n)
  | 0 => [fun _ => false]
  | n+1 => (masks n).map (push false) ++ (masks n).map (push true)

@[simp] theorem mem_masks (s : Mask n) : s ∈ masks n := by
  induction n with
  | zero =>
    have : s = (fun _ => false) := funext fun i => Fin.elim0 i
    simp [masks, this]
  | succ n ih =>
    have eq := split_mask s
    rw [masks]
    cases e : s 0 <;> rw [e] at eq
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, ih _, eq⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih _, eq⟩))

theorem masks_unique (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    rw [masks, List.nodup_append]
    exact ⟨unique_map _ (fun _ _ h => (push_cancel h).2) ih,
      unique_map _ (fun _ _ h => (push_cancel h).2) ih,
      no_overlap _ _ (fun _ _ h => Bool.false_ne_true (push_cancel h).1)⟩

@[simp] theorem count_masks (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [masks, ih, Nat.pow_succ]; omega

def newMark (s : Mask n) : Mark (n+1) := (push true s, 0)
def keep (b : Bool) (p : Mark n) : Mark (n+1) := (push b p.1, p.2.succ)

def marks : (n : Nat) → List (Mark n)
  | 0 => []
  | n+1 => (masks n).map newMark ++
    ((marks n).map (keep false) ++ (marks n).map (keep true))

theorem mem_marks (s : Mask n) (i : Fin n) : (s,i) ∈ marks n ↔ s i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [marks, List.mem_append, List.mem_append]
    constructor
    · intro h
      rcases h with h | h | h
      · obtain ⟨m, _, e⟩ := List.mem_map.mp h
        have := congrArg (fun p : Mark (n+1) => p.1 p.2) e
        simpa [newMark] using this.symm
      all_goals
        obtain ⟨⟨m,j⟩, mem, e⟩ := List.mem_map.mp h
        have := congrArg (fun p : Mark (n+1) => p.1 p.2) e
        simpa [keep, (ih m j).mp mem] using this.symm
    · intro h
      have eq := split_mask s
      cases i using Fin.cases with
      | zero =>
        rw [h] at eq
        exact .inl (List.mem_map.mpr ⟨_, mem_masks _, Prod.ext eq rfl⟩)
      | succ i =>
        have mem := (ih (fun j => s j.succ) i).mpr h
        right
        cases e : s 0 <;> rw [e] at eq
        · exact .inl (List.mem_map.mpr ⟨_, mem, Prod.ext eq rfl⟩)
        · exact .inr (List.mem_map.mpr ⟨_, mem, Prod.ext eq rfl⟩)

theorem marks_unique (n : Nat) : (marks n).Nodup := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    have inj : ∀ b, ∀ p q : Mark n, keep b p = keep b q → p = q := by
      intro b p q e
      exact Prod.ext (push_cancel (congrArg Prod.fst e)).2
        (Fin.succ_inj.mp (congrArg Prod.snd e))
    rw [marks, List.nodup_append, List.nodup_append]
    refine ⟨unique_map _ (fun _ _ e => (push_cancel (congrArg Prod.fst e)).2)
      (masks_unique n), ⟨unique_map _ (inj _) ih, unique_map _ (inj _) ih,
      no_overlap _ _ (fun _ _ e => Bool.false_ne_true
        (push_cancel (congrArg Prod.fst e)).1)⟩, ?_⟩
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy <;>
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy <;> simp [newMark, keep] <;>
      exact fun _ e => Nat.noConfusion (show 0 = p.2.val + 1 from congrArg Fin.val e)

theorem count_marks (n : Nat) : (marks (n+1)).length = (n+1) * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [marks, List.length_append, List.length_map, List.length_append,
        List.length_map, List.length_map, count_masks, ih, Nat.pow_succ,
        Nat.succ_mul (n+1), ← Nat.mul_assoc]
    omega

def extras (n d : Nat) : List (Mask n) :=
  match d with
  | 0 => []
  | 1 => [fun _ => false]
  | _+2 => masks n

abbrev Label (n : Nat) := Sum (Mark n) (Mask n)

def labels (n d : Nat) : List (Label n) :=
  (marks n).map Sum.inl ++ (extras n d).map Sum.inr

theorem labels_unique (n d : Nat) : (labels n d).Nodup := by
  have hex : (extras n d).Nodup := by
    match d with
    | 0 | 1 => simp [extras]
    | k+2 => exact masks_unique n
  exact List.nodup_append.mpr ⟨unique_map _ (fun _ _ => Sum.inl.inj) (marks_unique n),
    unique_map _ (fun _ _ => Sum.inr.inj) hex, no_overlap _ _ (by simp)⟩

def optimum (n d : Nat) : Nat :=
  n * 2^(n-1) + (if d = 0 then 0 else if d = 1 then 1 else 2^n)

theorem count_labels (n d : Nat) : (labels n d).length = optimum n d := by
  have hm : (marks n).length = n * 2^(n-1) := by
    cases n with
    | zero => rfl
    | succ k => exact count_marks k
  match d with
  | 0 | 1 | _+2 => simp [labels, optimum, hm, extras]

end LevelTests
