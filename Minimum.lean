import Enumeration
import Separators

/-! The exact minimum size, with a matching explicit suite.
See exact_minimum for the main result and characterization for its refinement. -/
namespace LevelTests
variable {n d : Nat} {t : List (Point n)}

def probe (d : Nat) : Label n → Point n
  | .inl (s, i) => sample d s i
  | .inr s => base s

def suite (n d : Nat) := (labels n d).map (probe d)

theorem suite_complete (n d : Nat) : Complete d (suite n d) := by
  apply hits_suffice
  refine ⟨?_, ?_, ?_⟩
  · intro s i hi
    have mem : Sum.inl (s, i) ∈ labels n d :=
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, (mem_marks s i).mpr hi, rfl⟩))
    exact ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, sample_hits s i hi⟩
  · intro hd
    subst d
    have mem : Sum.inr (fun _ => false) ∈ labels n 1 := by simp [labels, extras]
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  · intro hd s
    have hex : s ∈ extras n d := by
      match d with
      | 0 | 1 => omega
      | _+2 => exact mem_masks s
    exact List.mem_map.mpr ⟨.inr s, List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨_, hex, rfl⟩)), rfl⟩

def Belongs (d : Nat) (x : Point n) : Label n → Prop
  | .inl (s, i) => support x = s ∧ Peak d i x
  | .inr s => x = base s ∧ s ∈ extras n d

theorem base_not_peak {s : Mask n} (hs : s ∈ extras n d) (i : Fin n) :
    ¬Peak d i (base s) := by
  intro p
  have gt := p.1
  match d with
  | 0 => simp [extras] at hs
  | 1 =>
    have e : s = (fun _ => false) := by simpa [extras] using hs
    simp [e, base] at gt
  | _+2 =>
    unfold base at gt
    split at gt <;> omega

theorem unique_label (x : Point n) (a b : Label n) (ha : Belongs d x a)
    (hb : Belongs d x b) : a = b := by
  match a, b with
  | .inl (s, i), .inl (u, j) =>
    obtain ⟨es, _, big⟩ := ha
    obtain ⟨eu, _, bigger⟩ := hb
    have eq : i = j := by
      apply Decidable.byContradiction
      intro ne
      have := big j (Ne.symm ne)
      have := bigger i ne
      omega
    rw [eq, ← es, ← eu]
  | .inr s, .inr u =>
    have e := congrArg support (ha.1.symm.trans hb.1)
    rw [support_base, support_base] at e
    rw [e]
  | .inr s, .inl (u, i) =>
    exact False.elim (base_not_peak ha.2 i (ha.1 ▸ hb.2))
  | .inl (s, i), .inr u =>
    exact False.elim (base_not_peak hb.2 i (hb.1 ▸ ha.2))

theorem all_labels_hit (h : Complete d t) (l : Label n) (mem : l ∈ labels n d) :
    ∃ x ∈ t, Belongs d x l := by
  obtain ⟨peaks, zero, all⟩ := hits_necessary h
  rcases List.mem_append.mp mem with hl | hr
  · obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hl
    exact peaks s i ((mem_marks s i).mp hi)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    refine ⟨base s, ?_, rfl, hs⟩
    match d with
    | 0 => simp [extras] at hs
    | 1 =>
      have e : s = (fun _ => false) := by simpa [extras] using hs
      rw [e]
      exact zero rfl
    | _+2 => exact all (by omega) s

theorem lower_bound (h : Complete d t) : optimum n d ≤ t.length := by
  classical
  let pick (x : Point n) : Label n :=
    if e : ∃ l, Belongs d x l then Classical.choose e else .inr (fun _ => false)
  have incl : labels n d ⊆ t.map pick := by
    intro l mem
    obtain ⟨x, hx, hit⟩ := all_labels_hit h l mem
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    have ex : ∃ l, Belongs d x l := ⟨l, hit⟩
    simp only [pick, dite_eq_left ex]
    exact unique_label x _ _ (Classical.choose_spec ex) hit
  have le := (labels_unique n d).length_le_of_subset incl
  simpa only [count_labels, List.length_map] using le

theorem exact_minimum (n d : Nat) :
    Complete d (suite n d) ∧
    (suite n d).length = n * 2^(n-1) + (if d = 0 then 0 else if d = 1 then 1 else 2^n) ∧
    ∀ t : List (Point n), Complete d t → (suite n d).length ≤ t.length := by
  refine ⟨suite_complete n d, by simp [suite, count_labels, optimum], ?_⟩
  intro t h
  simpa only [suite, List.length_map, count_labels] using lower_bound h

#print axioms characterization
#print axioms exact_minimum
end LevelTests
