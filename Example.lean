import Minimum

/-! The two-parameter example in the note, over all natural inputs. -/
namespace LevelTests

def plain : Expr 2 := .max (.var 0) (.var 1)
def guarded : Expr 2 :=
  .max plain (.imax (.imax (num 2 2) (.var 0)) (.var 1))

theorem one_point (x : Point 2) :
    eval x plain ≠ eval x guarded ↔ x 0 = 1 ∧ x 1 = 1 := by
  by_cases a : x 0 = 0 <;> by_cases b : x 1 = 0 <;>
    simp [plain, guarded, eval, a, b] <;> omega

theorem point_required (t : List (Point 2)) (h : Complete 2 t) :
    ∃ x ∈ t, x 0 = 1 ∧ x 1 = 1 := by
  apply Classical.byContradiction
  intro absent
  have eq : ∀ x ∈ t, eval x plain = eval x guarded := by
    intro x hx
    apply Decidable.byContradiction
    exact fun ne => absent ⟨x, hx, (one_point x).mp ne⟩
  have same := h plain guarded (by decide) (by decide) eq (fun _ => 1)
  exact (one_point _).mpr ⟨rfl, rfl⟩ same

theorem eight :
    Complete 2 (suite 2 2) ∧ (suite 2 2).length = 8 ∧
    ∀ t : List (Point 2), Complete 2 t → 8 ≤ t.length := by
  obtain ⟨ok, count, bound⟩ := exact_minimum 2 2
  rw [count] at bound
  exact ⟨ok, count, bound⟩

#print axioms one_point
#print axioms point_required
#print axioms eight
end LevelTests
