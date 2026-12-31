import CofactorCompute
open ConcreteF
def table : Fin 3 → Fin 2 → ℤ := fun j i =>
  if j = 2 then 1 else if j.val = i.val then 1 else 0
def sample : Fin 2 → ℤ := fun i => if i = 0 then -3 else -2
#eval minorTest table sample
#eval computeMinorSquares table sample
#eval (List.finRange 2).map (computeMinorDivisor table sample)
#eval minorTest table (-sample)
#eval computeMinorSquares table (-sample)
#eval (List.finRange 2).map (computeMinorDivisor table (-sample))
