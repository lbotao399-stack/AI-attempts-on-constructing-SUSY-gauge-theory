import ActualStationaryLaurentMonomialDivision432
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Exact signed monomial division roster for every integral
exponent of the actual independent momentum coordinates. -/
def actualLaurentSignedDiv432 : ℤ→ℂ→ℂ
  | .ofNat n,z=>actualLaurentPositiveDiv432 n z
  | .negSucc n,z=>actualLaurentNegativeDiv432 (n+1) z

theorem actualLaurentSignedDiv_mul432 (a:ℤ)(z:ℂ)(hz:z≠0):
    (z-1)*actualLaurentSignedDiv432 a z=z^a-1:=by
  cases a with
  | ofNat n=>
    simpa [actualLaurentSignedDiv432] using actualLaurentPositiveDiv_mul432 n z
  | negSucc n=>
    simpa [actualLaurentSignedDiv432,Int.negSucc_eq] using
      actualLaurentNegativeDiv_mul432 (n+1) z hz

/-- Actual physical four-coordinate degree-zero Hadamard
preimage of a Laurent monomial minus its value at z=1.
Coordinate order fixed to the physical four axes. -/
def actualLaurentHadamardMonomial432 (a:Fin 4→ℤ)(z:Fin 4→ℂ):Fin 4→ℂ:=
  ![actualLaurentSignedDiv432 (a 0) (z 0),
    z 0^(a 0)*actualLaurentSignedDiv432 (a 1) (z 1),
    (z 0^(a 0)*z 1^(a 1))*actualLaurentSignedDiv432 (a 2) (z 2),
    (z 0^(a 0)*z 1^(a 1)*z 2^(a 2))*actualLaurentSignedDiv432 (a 3) (z 3)]

/-- Actual independent four-axis contraction of the monomial
Hadamard preimage. This is the degree-zero correction used
in the true dependent-momentum C3/C4 lifted Laurent proof. -/
theorem actualLaurentHadamardMonomial_contract432
    (a:Fin 4→ℤ)(z:Fin 4→ℂ)(hz:∀i,z i≠0):
    (∑ i:Fin 4,(z i-1)*actualLaurentHadamardMonomial432 a z i)=
      (∏ i:Fin 4,z i^(a i))-1:=by
  rw [Fin.sum_univ_four,Fin.prod_univ_four]
  simp [actualLaurentHadamardMonomial432]
  calc
    _ =
      (z 0-1)*actualLaurentSignedDiv432 (a 0) (z 0)+
      z 0^(a 0)*((z 1-1)*actualLaurentSignedDiv432 (a 1) (z 1))+
      (z 0^(a 0)*z 1^(a 1))*((z 2-1)*actualLaurentSignedDiv432 (a 2) (z 2))+
      (z 0^(a 0)*z 1^(a 1)*z 2^(a 2))*((z 3-1)*actualLaurentSignedDiv432 (a 3) (z 3)):=by ring
    _= _ :=by
      rw [actualLaurentSignedDiv_mul432 _ _ (hz 0),
        actualLaurentSignedDiv_mul432 _ _ (hz 1),
        actualLaurentSignedDiv_mul432 _ _ (hz 2),
        actualLaurentSignedDiv_mul432 _ _ (hz 3)]
      ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLaurentSignedDiv_mul432
#print axioms Step17Source.Occupied.Marked.actualLaurentHadamardMonomial_contract432
