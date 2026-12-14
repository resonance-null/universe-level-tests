import Witnesses

/-! Exact identification by deterministic queries. Each edge carries the full natural
answer. A transcript succeeds when every compatible expression computes the same
function. A learner with a finite query bound can be truncated at that bound. -/
namespace SevenEight
open LevelTests

inductive Plan where
  | stop
  | ask (p : P) (next : Nat → Plan)

def path (e : E) : Plan → Tests
  | .stop => []
  | .ask p next => p :: path e (next (v e p))

def CanLearn (d k : Nat) : Prop :=
  ∃ t : Plan, ∀ e : E, depth e ≤ d →
    (path e t).length ≤ k ∧ Teaches d e (path e t)

def fixed : Tests → Plan
  | [] => .stop
  | p :: qs => .ask p (fun _ => fixed qs)

theorem path_fixed (e : E) (qs : Tests) : path e (fixed qs) = qs := by
  induction qs <;> simp_all [path, fixed]

theorem learn_eight (d : Nat) : CanLearn d 8 := by
  refine ⟨fixed (eight d), ?_⟩
  intro e he
  rw [path_fixed]
  exact ⟨Nat.le_refl _, fixed_eight d e he⟩

theorem learn_teach {d k} (h : CanLearn d k) : CanTeach d k := by
  obtain ⟨t, ht⟩ := h
  exact fun e he => ⟨_, ht e he⟩

private theorem count {qs : Tests} {ns : List Nat} (nodup : ns.Nodup)
    (cover : ∀ i ∈ ns, Seen qs i) : ns.length ≤ qs.length := by
  have sub : ns ⊆ qs.map label := fun {_} hx => cover _ hx
  simpa using nodup.length_le_of_subset sub

private theorem axes_count {qs : Tests} (h : BoundarySeen qs) {ks : List Nat}
    (nd : ([0,1,2,3,4] ++ ks).Nodup) (hs : ∀ i ∈ ks, Seen qs i) :
    5 + ks.length ≤ qs.length := by
  suffices ([0,1,2,3,4] ++ ks).length ≤ qs.length by simpa only [List.length_append, List.length_cons, List.length_nil] using this
  apply count nd
  intro i hi
  obtain ⟨a,b,c,d,e⟩ := h
  rcases List.mem_append.mp hi with m | m
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact hs i m

private theorem seven_of_B {qs : Tests} (h : Teaches 2 B qs) : 7 ≤ qs.length := by
  obtain ⟨edge,x,y⟩ := forceB h
  exact axes_count (ks := [7,8]) edge (by decide) (by simp [x,y])

private theorem eight_of_C {qs : Tests} (h : Teaches 3 C qs) : 8 ≤ qs.length := by
  obtain ⟨edge,o,x,y⟩ := forceC h
  exact axes_count (ks := [5,7,8]) edge (by decide) (by simp [o,x,y])

private theorem bad_A {qs : Tests} (h : Teaches 2 A qs)
    (bad : Seen qs 7 ∨ Seen qs 8) : 8 ≤ qs.length := by
  obtain ⟨edge,o,x,y⟩ := forceA h
  rcases bad with r | r
  · rcases y with d | l
    · exact axes_count (ks := [5,7,6]) edge (by decide) (by simp [o,r,d])
    · exact axes_count (ks := [5,7,8]) edge (by decide) (by simp [o,r,l])
  · rcases x with d | l
    · exact axes_count (ks := [5,8,6]) edge (by decide) (by simp [o,r,d])
    · exact axes_count (ks := [5,7,8]) edge (by decide) (by simp [o,r,l])

private theorem bad_B {qs : Tests} (h : Teaches 2 B qs)
    (bad : Seen qs 5 ∨ Seen qs 6) : 8 ≤ qs.length := by
  obtain ⟨edge,x,y⟩ := forceB h
  rcases bad with d | d
  · exact axes_count (ks := [5,7,8]) edge (by decide) (by simp [d,x,y])
  · exact axes_count (ks := [6,7,8]) edge (by decide) (by simp [d,x,y])

/-- The two transcripts cannot diverge before entering the positive quadrant. -/
private theorem fork (t : Plan) (visits : Seen (path A t) 5) :
    (Seen (path A t) 7 ∨ Seen (path A t) 8) ∨ (Seen (path B t) 5 ∨ Seen (path B t) 6) := by
  induction t with
  | stop => simp [Seen, path] at visits
  | ask p next ih =>
    by_cases edge : p.1 = 0 ∨ p.2 = 0
    · have eq : v A p = v B p := by
        rcases edge with x | x <;> simp [v, A, B, gated, axes, gate, eval, env, x, X, Y, two, one]
      have ne : label p ≠ 5 := by
        unfold label; (repeat' split) <;> omega
      simp only [path, Seen, List.map_cons, List.mem_cons, eq] at visits ⊢
      specialize ih (v B p) (visits.resolve_left (Ne.symm ne))
      unfold Seen at ih
      rcases ih with (w|w)|(w|w)
      · exact .inl (.inl (.inr w))
      · exact .inl (.inr (.inr w))
      · exact .inr (.inl (.inr w))
      · exact .inr (.inr (.inr w))
    · have region : label p = 7 ∨ label p = 8 ∨ label p = 5 ∨ label p = 6 := by
        unfold label; (repeat' split) <;> omega
      simp only [path, Seen, List.map_cons, List.mem_cons]
      rcases region with w|w|w|w <;> simp [w]

theorem learn_lower {k : Nat} (h : CanLearn 2 k) : 8 ≤ k := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨la,ha⟩ := ht A (by decide)
  obtain ⟨lb,hb⟩ := ht B (by decide)
  rcases fork t (forceA ha).2.1 with a|b
  · exact Nat.le_trans (bad_A ha a) la
  · exact Nat.le_trans (bad_B hb b) lb

theorem gap (k : Nat) : (CanTeach 2 k ↔ 7 ≤ k) ∧ (CanLearn 2 k ↔ 8 ≤ k) := by
  refine ⟨⟨?_,?_⟩,⟨learn_lower,?_⟩⟩
  · intro h
    obtain ⟨_,le,hq⟩ := h B (by decide)
    exact Nat.le_trans (seven_of_B hq) le
  · intro le e he
    obtain ⟨qs,u,w⟩ := teach_seven e he
    exact ⟨qs,Nat.le_trans u le,w⟩
  · intro le
    obtain ⟨t,ht⟩ := learn_eight 2
    exact ⟨t,fun e he => ⟨Nat.le_trans (ht e he).1 le,(ht e he).2⟩⟩

theorem no_gap (d k : Nat) (hd : 3 ≤ d) :
    (CanTeach d k ↔ 8 ≤ k) ∧ (CanLearn d k ↔ 8 ≤ k) := by
  have lower : CanTeach d k → 8 ≤ k := by
    intro h
    obtain ⟨qs,le,hq⟩ := h C (Nat.le_trans (by decide : depth C ≤ 3) hd)
    have h3 : Teaches 3 C qs := fun f hf => hq f (Nat.le_trans hf hd)
    exact Nat.le_trans (eight_of_C h3) le
  have upper : 8 ≤ k → CanLearn d k := by
    intro le
    obtain ⟨t,ht⟩ := learn_eight d
    exact ⟨t,fun e he => ⟨Nat.le_trans (ht e he).1 le,(ht e he).2⟩⟩
  exact ⟨⟨lower,fun x => learn_teach (upper x)⟩, ⟨fun x => lower (learn_teach x),upper⟩⟩

end SevenEight
#print axioms SevenEight.gap
#print axioms SevenEight.no_gap
