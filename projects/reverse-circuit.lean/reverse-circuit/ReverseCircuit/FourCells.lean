import ReverseCircuit.Strategy

/-! A two-input gate under row and column observations. -/

namespace ReverseCircuit.FourCells
open Strategy

abbrev Table := Fin 4 → Bool

def rows (t : Table) : Prop := t 0 ≠ t 1 ∧ t 2 ≠ t 3

def recorded (t : Table) : Prop := rows t ∧ t 0 ≠ t 2 ∧ t 1 ≠ t 3

def fill (a c : Bool) : Table := fun i =>
  match i.val with
  | 0 => a
  | 1 => !a
  | 2 => c
  | _ => !c

def candidate (a : Bool) : Table := fill a (!a)

theorem fill_rows (a c : Bool) : rows (fill a c) := by
  cases a <;> cases c <;> unfold rows <;> decide

theorem recover_rows {t : Table} (h : rows t) : fill (t 0) (t 2) = t := by
  have flip {u v : Bool} (ne : u ≠ v) : (!u) = v := by cases u <;> cases v <;> simp_all
  funext i
  have cells : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cells with rfl | rfl | rfl | rfl
  · rfl
  · exact flip h.1
  · rfl
  · exact flip h.2

theorem rows_iff (t : Table) : rows t ↔ ∃ a c, t = fill a c := by
  constructor
  · exact fun h => ⟨_,_,(recover_rows h).symm⟩
  · rintro ⟨a,c,rfl⟩
    exact fill_rows a c

theorem fill_injective {a b c d : Bool} (h : fill a c = fill b d) : a = b ∧ c = d :=
  ⟨congrFun h 0,congrFun h 2⟩

theorem valid (a : Bool) : recorded (candidate a) := by
  cases a <;> unfold recorded rows <;> decide

theorem recover {t : Table} (h : recorded t) : candidate (t 0) = t := by
  have flip : (!t 0) = t 2 := by
    have ne := h.2.1
    cases ha : t 0 <;> cases hc : t 2 <;> simp_all
  exact (congrArg (fill (t 0)) flip).trans (recover_rows h.1)

theorem exactly_two (t : Table) : recorded t ↔ t = candidate false ∨ t = candidate true := by
  constructor
  · intro h
    have eq := (recover h).symm
    cases e : t 0 <;> rw [e] at eq
    · exact .inl eq
    · exact .inr eq
  · rintro (rfl|rfl) <;> exact valid _

theorem distinct : candidate false ≠ candidate true := fun h => Bool.false_ne_true (congrFun h 0)

def compareCells (t : Table) (ij : Fin 4 × Fin 4) : Bool := t ij.1 == t ij.2

theorem complement_invariant (t : Table) (q : Fin 4 × Fin 4) :
    compareCells (fun i => !(t i)) q = compareCells t q := by
  simp only [compareCells]
  cases t q.1 <;> cases t q.2 <;> rfl

theorem same_answers (q : Fin 4 × Fin 4) :
    compareCells (candidate false) q = compareCells (candidate true) q := by
  have flip : (fun i => !(candidate false i)) = candidate true := by
    funext i
    have cells : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cells with rfl | rfl | rfl | rfl <;> rfl
  exact (complement_invariant (candidate false) q).symm.trans
    (congrArg (fun t => compareCells t q) flip)

/-- Even adaptive comparisons recover exactly the properties already
constant over the candidates. -/
theorem comparisons_iff {R : Type} (goal : Table → R) :
    (∃ s, Strategy.Solves s recorded compareCells goal) ↔
      goal (candidate false) = goal (candidate true) := by
  constructor
  · rintro ⟨s,h⟩
    exact necessary h (valid false) (valid true) same_answers
  · intro eq
    refine ⟨.done (goal (candidate false)),fun t h => ?_⟩
    rcases (exactly_two t).mp h with rfl | rfl
    · rfl
    · exact eq

theorem impossible (s : Strategy (Fin 4 × Fin 4) Table) :
    ¬s.Solves recorded compareCells id :=
  fun ok => distinct ((comparisons_iff id).mp ⟨s,ok⟩)

theorem construct :
    ∃ s : Strategy (Fin 4 × Fin 4) Table, s.depth = 0 ∧
      ∀ t, recorded t → recorded (run compareCells t s) :=
  ⟨.done (candidate false),rfl,fun _ _ => valid false⟩

def direct : Strategy (Fin 4) Table := .ask 0 (.done (candidate false)) (.done (candidate true))

theorem direct_exact :
    direct.depth = 1 ∧ direct.Solves recorded (fun t i => t i) id ∧
    ∀ s : Strategy (Fin 4) Table, s.Solves recorded (fun t i => t i) id → 1 ≤ s.depth := by
  refine ⟨rfl,?_,fun _ h => positive h (valid false) (valid true) distinct⟩
  intro t h
  rcases (exactly_two t).mp h with rfl | rfl <;> rfl

end ReverseCircuit.FourCells
