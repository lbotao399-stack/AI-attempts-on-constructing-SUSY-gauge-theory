import XuGap.ActualOriginalOddShortCumulant
noncomputable section
open scoped BigOperators
namespace XuGap
/-- Actual F12 X composite, four ordered odd labels. The three perfect
matchings use pairing order (12)(34), (13)(24), (14)(23); the fermion
Pfaffian sign is (+,-,+). At a fixed gauge-color diagonal free
covariance, the same matching on the Maxwell and Majorana slots gives
two color loops, while different matchings give one. -/
def actualOddWickFour (n:ℕ) (F X:Fin 3→ℂ):ℂ:=
  ∑ i:Fin 3,∑ j:Fin 3,(if j=1 then -1 else 1)*(if i=j then (n:ℂ)^2 else n)*F i*X j
def actualOddWickDisconnected (n:ℕ) (F X:Fin 3→ℂ):ℂ:=
  (n:ℂ)^2*(F 0*X 0-F 1*X 1+F 2*X 2)
def actualOddWickConnected (n:ℕ) (F X:Fin 3→ℂ):ℂ:=
  (n:ℂ)*(F 0*(-X 1+X 2)+F 1*(X 0+X 2)+F 2*(X 0-X 1))
/-- Exact 9-pairing split for the physical four-field Wick read,
including the six true connected terms and all actual exchange signs. -/
theorem actualOddWickFour_split (n:ℕ) (F X:Fin 3→ℂ):
    actualOddWickFour n F X=actualOddWickDisconnected n F X+actualOddWickConnected n F X:=by
  unfold actualOddWickFour actualOddWickDisconnected actualOddWickConnected
  simp [Fin.sum_univ_succ]
  ring
#print axioms actualOddWickFour_split
end XuGap
