import UniverseSparseWitness
/-! Identifying numerical functions of two natural inputs. Only Init is required. -/
namespace SevenEight
open LevelTests
abbrev E := LevelExpr Bool
abbrev P := Nat × Nat
abbrev Tests := List P
def env (p : P) (i : Bool) : Nat := if i then p.2 else p.1
def v (e : E) (p : P) := eval (env p) e

def Teaches (d : Nat) (e : E) (qs : Tests) : Prop :=
  ∀ f : E, depth f ≤ d → (∀ p ∈ qs, v e p = v f p) → ∀ p, v e p = v f p

def CanTeach (d k : Nat) : Prop :=
  ∀ e : E, depth e ≤ d → ∃ qs : Tests, qs.length ≤ k ∧ Teaches d e qs

def boundary (h : Nat) : Tests := [(0,0), (1,0), (0,1), (h,0), (0,h)]
def eight (d : Nat) := boundary (d+2) ++ [(1,1), (d+2,1), (1,d+2)]

theorem fixed_eight (d : Nat) (e : E) (he : depth e ≤ d) :
    Teaches d e (eight d) := by
  intro f hf agree p
  have on (r : Bool → Nat) (m : (r false, r true) ∈ eight d) :
      eval r e = eval r f := by
    have same : env (r false, r true) = r := by funext i; cases i <;> rfl
    simpa only [v, same] using agree _ m
  apply (sparse_equivalence e f (d+2) (by omega)).mpr _ (env p)
  intro r
  by_cases hx : r false = 0 <;> by_cases hy : r true = 0
  all_goals
    constructor
    · apply on; simp [supportBase, hx, hy, eight, boundary]
    · intro i hi; cases i <;> apply on <;>
        simp_all only [spike, supportBase, eight, boundary] <;> simp_all

private theorem inc (e : E) {p q : P} (x : p.1 ≤ q.1) (y : p.2 ≤ q.2) :
    v e p ≤ v e q := by
  apply monotone; intro i; cases i; exact x; exact y

private theorem inactive (e : E) {p q : P}
    (cond : ∀ i, env p i = env q i ∨ 4 ≤ env p i) (h : v e p < 4) :
    v e p = v e q := by
  unfold v at *
  induction e with
  | zero => rfl
  | var i => simp only [eval] at *; specialize cond i; omega
  | succ a ih => simp only [eval] at *; rw [ih (by omega)]
  | max a b ha hb =>
    simp only [eval] at *
    rw [ha (by omega), hb (by omega)]
  | imax a b ha hb =>
    simp only [eval] at *
    by_cases hz : eval (env p) b = 0
    · simp [hz, ← hb (by omega)]
    · simp [hz] at h
      rw [← hb (by omega), ha (by omega)]

private theorem flat (e : E) (hx : v e (4,0) < 4) (hy : v e (0,4) < 4) :
    ∀ p, v e p = v e (0,0) := by
  unfold v at *
  induction e with
  | zero => exact fun _ => rfl
  | var i => cases i <;> simp [eval, env] at *
  | succ a ih =>
    intro p; simp only [eval] at *
    rw [ih (by omega) (by omega) p]
  | max a b ha hb =>
    intro p; simp only [eval] at *
    rw [ha (by omega) (by omega) p, hb (by omega) (by omega) p]
  | imax a b ha hb =>
    intro p; simp only [eval] at *
    have bx : eval (env (4,0)) b < 4 := by split at hx <;> omega
    have by' : eval (env (0,4)) b < 4 := by split at hy <;> omega
    specialize hb bx by'
    rw [hb p]
    rw [hb (4,0)] at hx
    rw [hb (0,4)] at hy
    split
    · rfl
    · split at hx <;> split at hy <;> try omega
      rw [ha (by omega) (by omega) p]

private theorem speed (e : E) (p q : P) (k : Nat) (h : SameSupport (env p) (env q))
    (x : p.1 ≤ q.1 + k) (y : p.2 ≤ q.2 + k) : v e p ≤ v e q + k := by
  obtain ⟨i, a, _, he, hl⟩ := dominant_atom e (env p)
  specialize hl (env q) h
  have hle : atom (env p) i ≤ atom (env q) i + k := by
    cases i with
    | none => exact Nat.zero_le _
    | some j => cases j; exact x; exact y
  unfold v; omega

private theorem peak (e : E) (he : depth e ≤ 2) (n : Nat) (hn : 0 < n) :
    v e (n,n) ≤ 2 ∨ v e (n,n) + 4 ≤ v e (4,1) + n ∨
    v e (n,n) + 4 ≤ v e (1,4) + n := by
  obtain ⟨i, a, ha, heq, hl⟩ := dominant_atom e (env (n,n))
  have x := hl (env (4,1)) (by intro j; cases j <;> simp [env] <;> omega)
  have y := hl (env (1,4)) (by intro j; cases j <;> simp [env] <;> omega)
  unfold v
  match i with
  | none | some false | some true =>
    simp only [atom, env, Bool.false_eq_true, ↓reduceIte] at heq x y
    omega

private theorem pressures (e : E) (he : depth e ≤ 2) :
    (v e (4,1) < 4 → v e (1,1) = v e (0,1)) ∧
    (v e (1,4) < 4 → v e (1,1) = v e (1,0)) ∧
    (v e (4,0) < 4 → v e (0,4) < 4 → v e (4,1) < 4) ∧
    v e (4,0) ≤ v e (4,1) ∧ v e (0,4) ≤ v e (1,4) ∧
    v e (1,0) ≤ v e (1,1) ∧ v e (0,1) ≤ v e (1,1) ∧
    v e (4,1) ≤ v e (1,1) + 3 ∧ v e (1,4) ≤ v e (1,1) + 3 ∧
    v e (4,1) ≤ v e (2,2) + 2 ∧ v e (1,4) ≤ v e (2,2) + 2 ∧
    (v e (1,1) ≤ 2 ∨ v e (1,1) + 4 ≤ v e (4,1) + 1 ∨ v e (1,1) + 4 ≤ v e (1,4) + 1) ∧
    (v e (2,2) ≤ 2 ∨ v e (2,2) + 4 ≤ v e (4,1) + 2 ∨ v e (2,2) + 4 ≤ v e (1,4) + 2) := by
  refine ⟨?_, ?_, ?_, inc _ (by decide) (by decide), inc _ (by decide) (by decide),
    inc _ (by decide) (by decide), inc _ (by decide) (by decide), ?_, ?_, ?_, ?_,
    peak e he 1 (by decide), peak e he 2 (by decide)⟩
  · intro h
    exact (inactive e (q := (1,1)) (by intro i; cases i <;> decide) h).symm.trans
      (inactive e (q := (0,1)) (by intro i; cases i <;> decide) h)
  · intro h
    exact (inactive e (q := (1,1)) (by intro i; cases i <;> decide) h).symm.trans
      (inactive e (q := (1,0)) (by intro i; cases i <;> decide) h)
  · intro x y
    rw [flat e x y (4,1), ← flat e x y (4,0)]; exact x
  all_goals exact speed _ _ _ _ (by intro i; cases i <;> decide) (by decide) (by decide)

/-- Five samples on the axes. Pick a further pair using the target's values. -/
theorem teach_seven : CanTeach 2 7 := by
  intro e he
  have Einfo := pressures e he
  let pair : Tests :=
    if v e (4,1) = 4 ∧ v e (1,4) = 4 ∧ v e (1,0) < 2 ∧ v e (0,1) < 2 then
      if v e (1,1) = 2 then [(1,1),(2,2)]
      else if 4 ≤ v e (4,0) then [(1,1),(1,4)] else [(1,1),(4,1)]
    else [(4,1),(1,4)]
  refine ⟨boundary 4 ++ pair, ?_, ?_⟩
  · unfold pair; split <;> repeat' first | split | decide
  intro f hf agree
  have Finfo := pressures f hf
  apply fixed_eight 2 e he f hf
  simp only [List.mem_append, boundary, eight, List.mem_cons, List.not_mem_nil,
     or_false, Nat.reduceAdd] at agree ⊢
  have h0 := agree (0,0) (by simp)
  have h1 := agree (1,0) (by simp)
  have h2 := agree (0,1) (by simp)
  have h3 := agree (4,0) (by simp)
  have h4 := agree (0,4) (by simp)
  have tail : ∀ p ∈ pair, v e p = v f p := fun p hp => agree p (Or.inr hp)
  have rest : v e (1,1) = v f (1,1) ∧ v e (4,1) = v f (4,1) ∧
      v e (1,4) = v f (1,4) := by
    obtain ⟨ex,ey,fl,_,_,ea,eb,es,et,_,_,ep,eq⟩ := Einfo
    obtain ⟨fx,fy,_,mx,my,fa,fb,fs,ft,tx,ty,fp,_⟩ := Finfo
    unfold pair at tail
    split at tail
    · clear ex ey ea eb es et fa fb fp
      split at tail
      · clear mx my fl ep fs ft
        have u := tail (1,1) (by simp)
        have w := tail (2,2) (by simp)
        omega
      · clear eq tx ty fx fy
        split at tail
        · have u := tail (1,1) (by simp)
          have w := tail (1,4) (by simp)
          omega
        · have u := tail (1,1) (by simp)
          have w := tail (4,1) (by simp)
          omega
    · clear fl mx my tx ty eq
      have u := tail (4,1) (by simp)
      have w := tail (1,4) (by simp)
      refine ⟨?_,u,w⟩
      by_cases small : v e (4,1) < 4
      · rw [ex small, fx (u ▸ small), h2]
      by_cases small' : v e (1,4) < 4
      · rw [ey small', fy (w ▸ small'), h1]
      clear ex ey fx fy
      omega
  intro p hp
  rcases hp with h | (rfl | rfl | rfl)
  · exact agree p (.inl h)
  · exact rest.1
  · exact rest.2.1
  · exact rest.2.2
end SevenEight
#print axioms SevenEight.teach_seven
