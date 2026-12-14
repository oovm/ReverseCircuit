import ReverseCircuit.FourCells

/-! A one-question tree cannot return three distinct answers.
The lower bound allows the second question to depend on the first. -/

namespace ReverseCircuit

theorem Strategy.three_outputs {X Q R : Type} {s : Strategy Q R}
    {consistent : X → Prop} {respond : X → Q → Bool} {goal : X → R}
    (ok : s.Solves consistent respond goal) {x y z : X}
    (hx : consistent x) (hy : consistent y) (hz : consistent z)
    (xy : goal x ≠ goal y) (xz : goal x ≠ goal z) (yz : goal y ≠ goal z) :
    2 ≤ s.depth := by
  cases s with
  | done r => exact (xy ((ok x hx).symm.trans (ok y hy))).elim
  | ask q no yes =>
    have pair {a b : X} (ha : consistent a) (hb : consistent b)
        (ne : goal a ≠ goal b) (eq : respond a q = respond b q) :
        1 ≤ max no.depth yes.depth := by
      have e := ok a ha
      have f := ok b hb
      rw [run,eq] at e
      rw [run] at f
      cases h : respond b q with
      | false =>
        simp only [h, Bool.false_eq_true, ↓reduceIte] at e f
        cases no with
        | done => exact (ne (e.symm.trans f)).elim
        | ask => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_max_left _ _)
      | true =>
        simp only [h, ↓reduceIte] at e f
        cases yes with
        | done => exact (ne (e.symm.trans f)).elim
        | ask => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_max_right _ _)
    apply Nat.succ_le_succ
    by_cases h : respond x q = respond y q
    · exact pair hx hy xy h
    by_cases g : respond x q = respond z q
    · exact pair hx hz xz g
    apply pair hy hz yz
    cases a : respond x q <;> cases b : respond y q <;> cases c : respond z q <;>
      simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false]

namespace FourCells

def readRows : Strategy (Fin 4) Table :=
  .ask 0 (.ask 2 (.done (fill false false)) (.done (fill false true)))
         (.ask 2 (.done (fill true false)) (.done (fill true true)))

theorem rows_exact :
    readRows.depth = 2 ∧ readRows.Solves rows (fun t i => t i) id ∧
    ∀ s : Strategy (Fin 4) Table, s.Solves rows (fun t i => t i) id → 2 ≤ s.depth := by
  refine ⟨rfl,?_,?_⟩
  · intro t h
    obtain ⟨a,c,rfl⟩ := (rows_iff _).mp h
    cases a <;> cases c <;> rfl
  · intro s h
    exact Strategy.three_outputs h (fill_rows false false) (fill_rows false true)
      (fill_rows true false) (fun eq => Bool.false_ne_true (fill_injective eq).2)
      (fun eq => Bool.false_ne_true (fill_injective eq).1)
      (fun eq => Bool.false_ne_true (fill_injective eq).1)

end FourCells
end ReverseCircuit
