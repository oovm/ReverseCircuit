import ReverseCircuit.Basic

/-! A finite adaptive tree can make a new choice after each answer.
The same tree has to work for every object consistent with the record. -/

namespace ReverseCircuit

inductive Strategy (Question Result : Type) where
  | done (answer : Result)
  | ask (q : Question) (no yes : Strategy Question Result)

namespace Strategy
variable {X Q R : Type}

def run (respond : X → Q → Bool) (x : X) : Strategy Q R → R
  | .done r => r
  | .ask q no yes => if respond x q then run respond x yes else run respond x no

def depth : Strategy Q R → Nat
  | .done _ => 0
  | .ask _ no yes => max no.depth yes.depth + 1

def Solves (s : Strategy Q R) (consistent : X → Prop)
    (respond : X → Q → Bool) (goal : X → R) : Prop :=
  ∀ x, consistent x → run respond x s = goal x

theorem indistinguishable (s : Strategy Q R) (respond : X → Q → Bool)
    {x y : X} (h : ∀ q, respond x q = respond y q) :
    run respond x s = run respond y s := by
  induction s with
  | done => rfl
  | ask q no yes ih jh => rw [run,run,h q,ih,jh]

theorem necessary {s : Strategy Q R} {consistent : X → Prop}
    {respond : X → Q → Bool} {goal : X → R} (ok : s.Solves consistent respond goal)
    {x y : X} (hx : consistent x) (hy : consistent y)
    (same : ∀ q, respond x q = respond y q) : goal x = goal y :=
  (ok x hx).symm.trans ((indistinguishable s respond same).trans (ok y hy))

theorem positive {s : Strategy Q R} {consistent : X → Prop}
    {respond : X → Q → Bool} {goal : X → R} (ok : s.Solves consistent respond goal)
    {x y : X} (hx : consistent x) (hy : consistent y) (ne : goal x ≠ goal y) :
    1 ≤ s.depth := by
  cases s with
  | done r => exact (ne ((ok x hx).symm.trans (ok y hy))).elim
  | ask => exact Nat.succ_pos _

theorem zero_iff {consistent : X → Prop} {respond : X → Q → Bool} {goal : X → R} :
    (∃ s : Strategy Q R, s.depth = 0 ∧ s.Solves consistent respond goal) ↔
    ∃ r, ∀ x, consistent x → r = goal x := by
  constructor
  · rintro ⟨s,h,ok⟩
    cases s with
    | done r => exact ⟨r,ok⟩
    | ask => simp [depth] at h
  · rintro ⟨r,h⟩
    exact ⟨.done r,rfl,h⟩

end Strategy
end ReverseCircuit
