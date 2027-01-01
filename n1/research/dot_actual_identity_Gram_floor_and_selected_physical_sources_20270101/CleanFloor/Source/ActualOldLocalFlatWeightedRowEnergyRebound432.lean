import ActualOldRecordCrossingCurlEnergyRebound432

/-! Exact two positive old flat direct/noise row prices. Physical
fine curl uses cdfine/384 and the rooted noise value κ/384. This
receiver does not reweight the actual selected rows, but converts
the already derived pointwise physical curl estimate to square norm
with these genuine coefficients. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldLocalFlatFineEnergy432(A:Cochain n)(Faces:Finset (Site n × Fin 4 × Fin 4))(cd:ℝ):ℝ:=
  ∑p∈Faces,(Real.sqrt (cd/384)*curl A p.1 p.2.1 p.2.2)^2

theorem actualOldLocalFlatFineEnergy_eq432(A:Cochain n)(Faces:Finset (Site n × Fin 4 × Fin 4))
    (cd:ℝ)(hcd:0<cd):
    actualOldLocalFlatFineEnergy432 A Faces cd=cd/384*actualOldLocalCurlEnergy432 A Faces:=by
  unfold actualOldLocalFlatFineEnergy432 actualOldLocalCurlEnergy432
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [mul_pow,Real.sq_sqrt (by positivity : 0≤cd/384)]

theorem actualOldLocalFlatInternalWeightedSquare432(A:Cochain n)(Faces:Finset (Site n × Fin 4 × Fin 4))
    (e:Link n)(C cd:ℝ)(hC:0≤C)(hcd:0<cd)
    (h:|A e|≤C*Real.sqrt (actualOldLocalCurlEnergy432 A Faces)):
    (A e)^2≤(384*C^2/cd)*actualOldLocalFlatFineEnergy432 A Faces cd:=by
  have hE:=actualOldLocalCurlEnergy_nonneg432 A Faces
  have hsq:=pow_le_pow_left₀ (abs_nonneg (A e)) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hE] at hsq
  rw [actualOldLocalFlatFineEnergy_eq432 A Faces cd hcd]
  have heq:(384*C^2/cd)*(cd/384*actualOldLocalCurlEnergy432 A Faces)=C^2*actualOldLocalCurlEnergy432 A Faces:=by field_simp
  rw [heq]
  exact hsq

end
section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
noncomputable def actualOldLocalFlatNoiseEnergy432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:Cochain N.val)(κ:ℝ):ℝ:=
  (Real.sqrt (κ/384)*actualFirstRecordRootedBondLinear432 D A)^2

theorem actualOldLocalFlatCrossingWeightedSquare432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:Cochain N.val)(Faces:Finset (Site N.val × Fin 4 × Fin 4))
    (e:Link N.val)(C cd κ:ℝ)(hC:0≤C)(hcd:0<cd)(hκ:0<κ)
    (h:|A e-actualFirstRecordRootedBondLinear432 D A|≤C*Real.sqrt (actualOldLocalCurlEnergy432 A Faces)):
    (A e)^2≤(768*C^2/cd)*actualOldLocalFlatFineEnergy432 A Faces cd+
      (768/κ)*actualOldLocalFlatNoiseEnergy432 D A κ:=by
  have hE:=actualOldLocalCurlEnergy_nonneg432 A Faces
  have hsq:=pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hE] at hsq
  have htri:(A e)^2≤2*(A e-actualFirstRecordRootedBondLinear432 D A)^2+
      2*(actualFirstRecordRootedBondLinear432 D A)^2:=by
    nlinarith [sq_nonneg (A e-2*actualFirstRecordRootedBondLinear432 D A)]
  rw [actualOldLocalFlatFineEnergy_eq432 A Faces cd hcd,actualOldLocalFlatNoiseEnergy432,
    mul_pow,Real.sq_sqrt (by positivity : 0≤κ/384)]
  have h1:(768*C^2/cd)*(cd/384*actualOldLocalCurlEnergy432 A Faces)=
    2*(C^2*actualOldLocalCurlEnergy432 A Faces):=by field_simp; ring
  have h2:(768/κ)*(κ/384*(actualFirstRecordRootedBondLinear432 D A)^2)=
    2*(actualFirstRecordRootedBondLinear432 D A)^2:=by field_simp; ring
  rw [h1,h2]
  nlinarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalFlatInternalWeightedSquare432
#print axioms Step17Source.Occupied.Marked.actualOldLocalFlatCrossingWeightedSquare432
