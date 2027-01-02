import ActualExplicitCanonicalStationaryBankJan02

/-! Explicit normalized SO(3)-adjoint invariant projection on the
actual stationary raw graph color indices at each fixed geometric
label. k=1: epsilon; k=2: the three delta pairings, inverse Gram
I/6-J/30. This is a fresh coefficient source; measured actual
color-invariant tensors are fixed by this projector. Native replay
and adoption in the actual physical chronology are pending. -/
namespace Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

def actualColorDeltaJan02(a b:Fin 3):ℂ:=if a=b then 1 else 0

def actualColorEpsilonJan02(a b c:Fin 3):ℂ:=
  if (a=0∧b=1∧c=2)∨(a=1∧b=2∧c=0)∨(a=2∧b=0∧c=1)
  then 1
  else if a=b∨a=c∨b=c then 0 else -1

def actualRawGraphColorProjectFirstJan02 {N:ℕ+}
    (B:PhysicalRawDegreeRow N 1):PhysicalRawDegreeRow N 1:=
  fun i j args colors a b=>
    actualColorEpsilonJan02 a b (colors 0) *
      ((∑p:Fin 3,∑q:Fin 3,∑r:Fin 3,
        actualColorEpsilonJan02 p q r * B i j args (fun _=>r) p q)/6)

def actualColorPairingJan02(k:Fin 3)(a b c d:Fin 3):ℂ:=
  if k=0 then actualColorDeltaJan02 a b*actualColorDeltaJan02 c d
  else if k=1 then actualColorDeltaJan02 a c*actualColorDeltaJan02 b d
  else actualColorDeltaJan02 a d*actualColorDeltaJan02 b c

def actualColorPairGramInverseJan02(i j:Fin 3):ℂ:=
  actualColorDeltaJan02 i j/6-1/30

def actualRawGraphColorProjectSecondJan02 {N:ℕ+}
    (B:PhysicalRawDegreeRow N 2):PhysicalRawDegreeRow N 2:=
  fun i j args colors a b =>
    ∑k:Fin 3,actualColorPairingJan02 k a b (colors 0) (colors 1) *
      (∑l:Fin 3,actualColorPairGramInverseJan02 k l *
        ∑p:Fin 3,∑q:Fin 3,∑r:Fin 3,∑s:Fin 3,
          actualColorPairingJan02 l p q r s * B i j args (![r,s] : Fin 2→Fin 3) p q)

/-- Exact finite Gram identity of the three rank-four pairings. -/
theorem actualColorPairGramJan02(k l:Fin 3):
    (∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,∑d:Fin 3,
      actualColorPairingJan02 k a b c d*actualColorPairingJan02 l a b c d)=
      (if k=l then 9 else 3:ℂ):=by
  fin_cases k <;> fin_cases l <;>
    norm_num [actualColorPairingJan02,actualColorDeltaJan02,Fin.sum_univ_three]

theorem actualColorPairGramInverseCheckJan02(k l:Fin 3):
    (∑j:Fin 3,(if k=j then 9 else 3:ℂ)*actualColorPairGramInverseJan02 j l)=
      actualColorDeltaJan02 k l:=by
  fin_cases k <;> fin_cases l <;>
    norm_num [actualColorPairGramInverseJan02,actualColorDeltaJan02,Fin.sum_univ_three]

theorem actualColorEpsilonNormJan02:
    (∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,actualColorEpsilonJan02 a b c^2)=6:=by
  norm_num [actualColorEpsilonJan02,Fin.sum_univ_three]

end
end Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
