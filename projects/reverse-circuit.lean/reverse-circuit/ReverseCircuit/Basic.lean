namespace ReverseCircuit

structure Observation where
  input : Fin 4
  output : Option Bool

def compatible (observations : List Observation) : Prop :=
  observations.Pairwise fun left right => left.input ≠ right.input ∨ left.output = right.output

end ReverseCircuit
