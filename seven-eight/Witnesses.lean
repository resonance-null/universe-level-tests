import Teaching

/-! Concrete terms force visits to specific regions of the infinite domain. -/
namespace SevenEight
open LevelTests
abbrev X : E := .var false
abbrev Y : E := .var true
abbrev one : E := .succ .zero
abbrev two : E := .succ one
abbrev three : E := .succ two

def axes : E := .max one (.max X Y)
def gate (z : E) : E := .imax (.imax z X) Y
def gated (z : E) : E := .max axes (gate z)
def A := gated two
def B := gated (.max (.succ (.succ X)) (.succ (.succ Y)))
def C := gated (.max three (.max (.succ X) (.succ Y)))

/-- 0..4 are axis regions. 5,6 split the positive diagonal. 7,8 are its sides. -/
def label (p : P) : Nat :=
  if p.1 = 0 then (if p.2 = 0 then 0 else if p.2 = 1 then 1 else 2)
  else if p.2 = 0 then (if p.1 = 1 then 3 else 4)
  else if p.1 = p.2 then (if p.1 = 1 then 5 else 6)
  else if p.1 > p.2 then 7 else 8

def Seen (qs : Tests) (k : Nat) := k ∈ qs.map label

def BoundarySeen (qs : Tests) :=
  Seen qs 0 ∧ Seen qs 1 ∧ Seen qs 2 ∧ Seen qs 3 ∧ Seen qs 4

private theorem need {qs : Tests} {d : Nat} {e : E} (h : Teaches d e qs)
    (other : E) (hd : depth other ≤ d) (w : P) (ne : v e w ≠ v other w) :
    ∃ p ∈ qs, v e p ≠ v other p := by
  apply Classical.byContradiction
  intro absent
  exact ne (h other hd (fun p hp => Decidable.byContradiction fun diff =>
    absent ⟨p,hp,diff⟩) w)

private theorem inferLabel {qs : Tests} {k : Nat} {p : P}
    (m : p ∈ qs) (e : label p = k) : Seen qs k := List.mem_map.mpr ⟨p,m,e⟩

private theorem A0 {qs : Tests} (h : Teaches 2 A qs) : Seen qs 0 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max X Y) (gate two)) (by decide) (0, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem A1 {qs : Tests} (h : Teaches 2 A qs) : Seen qs 1 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max A (.imax two Y)) (by decide) (0, 1) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem A2 {qs : Tests} (h : Teaches 2 A qs) : Seen qs 2 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max one X) (.imax (.imax two Y) X)) (by decide) (0, 2) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem A3 {qs : Tests} (h : Teaches 2 A qs) : Seen qs 3 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max A (.imax two X)) (by decide) (1, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem A4 {qs : Tests} (h : Teaches 2 A qs) : Seen qs 4 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max one Y) (gate two)) (by decide) (2, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem A5 {qs : Tests} (h : Teaches 2 A qs) : Seen qs 5 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max X Y)) (by decide) (1, 1) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem A6 {qs : Tests} (h : Teaches 2 A qs) : (Seen qs 6 ∨ Seen qs 7) := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max two (.succ X))) (by decide) (2, 1) (by decide)
  suffices label (x,y) = 6 ∨ label (x,y) = 7 by
    exact this.imp (inferLabel mem) (inferLabel mem)
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem A7 {qs : Tests} (h : Teaches 2 A qs) : (Seen qs 6 ∨ Seen qs 8) := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max two (.succ Y))) (by decide) (1, 2) (by decide)
  suffices label (x,y) = 6 ∨ label (x,y) = 8 by
    exact this.imp (inferLabel mem) (inferLabel mem)
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [A, v, gated, axes, gate, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

theorem forceA {qs : Tests} (h : Teaches 2 A qs) :
    BoundarySeen qs ∧ Seen qs 5 ∧ (Seen qs 6 ∨ Seen qs 7) ∧ (Seen qs 6 ∨ Seen qs 8) :=
  ⟨⟨A0 h, A1 h, A2 h, A3 h, A4 h⟩, A5 h, A6 h, A7 h⟩

private theorem B0 {qs : Tests} (h : Teaches 2 B qs) : Seen qs 0 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max X Y) (gate (.max (.succ (.succ X)) (.succ (.succ Y))))) (by decide) (0, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [B, v, gated, axes, gate, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem B1 {qs : Tests} (h : Teaches 2 B qs) : Seen qs 1 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max B (.imax two Y)) (by decide) (0, 1) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [B, v, gated, axes, gate, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem B2 {qs : Tests} (h : Teaches 2 B qs) : Seen qs 2 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max one X) (.imax (.imax (.max (.succ (.succ X)) (.succ (.succ Y))) Y) X)) (by decide) (0, 2) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [B, v, gated, axes, gate, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem B3 {qs : Tests} (h : Teaches 2 B qs) : Seen qs 3 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max B (.imax two X)) (by decide) (1, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [B, v, gated, axes, gate, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem B4 {qs : Tests} (h : Teaches 2 B qs) : Seen qs 4 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max one Y) (gate (.max (.succ (.succ X)) (.succ (.succ Y))))) (by decide) (2, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [B, v, gated, axes, gate, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem B5 {qs : Tests} (h : Teaches 2 B qs) : Seen qs 7 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max (.succ X) (.succ (.succ Y)))) (by decide) (2, 1) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [B, v, gated, axes, gate, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem B6 {qs : Tests} (h : Teaches 2 B qs) : Seen qs 8 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max (.succ (.succ X)) (.succ Y))) (by decide) (1, 2) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [B, v, gated, axes, gate, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

theorem forceB {qs : Tests} (h : Teaches 2 B qs) :
    BoundarySeen qs ∧ Seen qs 7 ∧ Seen qs 8 :=
  ⟨⟨B0 h, B1 h, B2 h, B3 h, B4 h⟩, B5 h, B6 h⟩

private theorem C0 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 0 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max X Y) (gate (.max three (.max (.succ X) (.succ Y))))) (by decide) (0, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem C1 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 1 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max C (.imax two Y)) (by decide) (0, 1) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem C2 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 2 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max one X) (.imax (.imax (.max three (.max (.succ X) (.succ Y))) Y) X)) (by decide) (0, 2) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem C3 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 3 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max C (.imax two X)) (by decide) (1, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem C4 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 4 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (.max (.max one Y) (gate (.max three (.max (.succ X) (.succ Y))))) (by decide) (2, 0) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem C5 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 5 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max two (.max (.succ X) (.succ Y)))) (by decide) (1, 1) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem C6 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 7 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max three (.max X (.succ Y)))) (by decide) (3, 1) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

private theorem C7 {qs : Tests} (h : Teaches 3 C qs) : Seen qs 8 := by
  obtain ⟨⟨x,y⟩, mem, diff⟩ := need h (gated (.max three (.max (.succ X) Y))) (by decide) (1, 3) (by decide)
  apply inferLabel mem
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [C, v, gated, axes, gate, three, two, one, X, Y, eval, env, hx, hy, label] at diff ⊢ <;>
    (repeat' split) <;> omega

theorem forceC {qs : Tests} (h : Teaches 3 C qs) :
    BoundarySeen qs ∧ Seen qs 5 ∧ Seen qs 7 ∧ Seen qs 8 :=
  ⟨⟨C0 h, C1 h, C2 h, C3 h, C4 h⟩, C5 h, C6 h, C7 h⟩

end SevenEight
