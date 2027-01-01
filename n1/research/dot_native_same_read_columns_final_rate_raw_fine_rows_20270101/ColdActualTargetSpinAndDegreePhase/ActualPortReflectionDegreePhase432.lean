import ActualPortExteriorReflectionReversal432
import YM.CF.Reflect.Cone
/-! The exact old pre-sigma star(chord) phase versus exterior
order reversal, with and without the additional actual opposite
seam minus per gluino. These are finite degree identities, not
an assumed equality of old positive and target negative half. -/
namespace Paper
open YM YM.CF Complex
noncomputable section
set_option maxHeartbeats 300000
def actualPortReflectDegreeChord432(n:ℕ):ℂ:=star (Reflect.chord (decide (n%2=1)))

theorem actualPortNegOneDegree432(n:ℕ):
    (-1:ℂ)^n=if n%2=0 then 1 else -1:=by
  have h:n=2*(n/2)+n%2:=by omega
  nth_rw 1 [h]
  rw [pow_add,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_mul]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]

theorem actualPortReflectDegreePhase432(n:ℕ):
    actualPortReflectDegreeChord432 n*Complex.I^n=actualPortExteriorReverseSign432 n:=by
  induction n with
  | zero=>simp [actualPortReflectDegreeChord432,Reflect.chord,actualPortExteriorReverseSign432]
  | succ n ih=>
    rw [actualPortExteriorReverseSign432,←ih,pow_succ,actualPortNegOneDegree432]
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · have h1:(n+1)%2=1:=by omega
      simp [actualPortReflectDegreeChord432,Reflect.chord,h,h1,Complex.conj_I]
      calc
        _=Complex.I^n * (-(Complex.I*Complex.I)):=by ring
        _=Complex.I^n:=by rw [Complex.I_mul_I,neg_neg,mul_one]
    · have h0:(n+1)%2=0:=by omega
      simp [actualPortReflectDegreeChord432,Reflect.chord,h,h0,Complex.conj_I]
      ring

theorem actualPortReflectDegreePhaseAfterSeam432(n:ℕ):
    actualPortReflectDegreeChord432 n*(-Complex.I)^n=
      (-1:ℂ)^n*actualPortExteriorReverseSign432 n:=by
  rw [show -Complex.I=(-1:ℂ)*Complex.I by ring,mul_pow,←actualPortReflectDegreePhase432]
  ring
end
end Paper
#print axioms Paper.actualPortReflectDegreePhase432
#print axioms Paper.actualPortReflectDegreePhaseAfterSeam432
