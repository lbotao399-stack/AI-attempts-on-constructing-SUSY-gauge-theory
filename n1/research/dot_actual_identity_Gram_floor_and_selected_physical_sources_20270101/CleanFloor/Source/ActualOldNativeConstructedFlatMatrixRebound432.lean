import ActualOldNativeUniformAllColorFlatMatrixRebound432
import ActualOldNativeRootedLinearMapsRebound432
import ActualOldNativeActiveGaugeColorLinearRebound432

/-! Actual old local flat matrix constructed from exact original
physical direct curl and SAME rooted D read operator composed
with true active-mask physical SU2 color lift. Original identity
channel typed fine row i=0 and noise are retained; other local
rows not used, set zero. No independent measured flat action
receipt; analytic equality with original numerical derivative
is used in curved comparison, not a fitted reference. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq Col:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)

def actualOldNativeConstructedFlatRowLinear432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Site N.val→SU2)(cd κ:ℝ)(a:RT):(Col→ℝ)→ₗ[ℝ]ℝ:=
  if a.1=h0 then
    match a.2 with
    | .inl (f,k,c)=>
      if k=0 then (Real.sqrt (1/384:ℝ)*Real.sqrt cd) •
        (actualOldCurlLinearMap432 f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)).comp
          (actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c)
      else 0
    | .inr (b,c)=> (-Real.sqrt (1/384:ℝ)*Real.sqrt κ) •
        (actualOldRecordRootedLinearMap432 (D b)).comp
          (actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c)
  else 0

def actualOldNativeConstructedFlatMatrix432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ):Col→Matrix RT Col ℝ:=
  fun i a q=>actualOldNativeConstructedFlatRowLinear432 N M L sites r tree D h0 (g i) cd κ a (Pi.single q 1)

theorem actualOldLinearMapUnitMatrixAction432 {G R:Type}[Fintype G][DecidableEq G]
    (F:R→(G→ℝ)→ₗ[ℝ]ℝ)(v:G→ℝ)(a:R):
    ((fun j q=>F j (Pi.single q 1):Matrix R G ℝ)*ᵥ v) a=F a v:=by
  have h:v=∑q:G,v q • Pi.single q 1:=by
    funext q
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  conv_rhs=>rw [h]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem actualOldNativeConstructedFlatMatrixApply432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(i:Col)(a:RT)(v:Col→ℝ):
    (actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ i *ᵥ v) a=
      actualOldNativeConstructedFlatRowLinear432 N M L sites r tree D h0 (g i) cd κ a v:=
  actualOldLinearMapUnitMatrixAction432 _ _ _

theorem actualOldNativeConstructedFlatMeasuredReceipt432
    (hL:0<L)(hNM:N.val=L*M.val)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ):
    actualOldNativeMeasuredFlatRowReceipt432 N M L sites r tree hL hNM D h0 g
      (actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ) cd κ:=by
  intro v i hi
  constructor
  · intro c f hf
    rw [actualOldNativeConstructedFlatMatrixApply432]
    simp only [actualOldNativeConstructedFlatRowLinear432,if_true,LinearMap.smul_apply,LinearMap.comp_apply,
      smul_eq_mul,actualOldCurlLinearMapApply432,actualOldNativeActiveGaugeColorLinearApply432]
  · intro hc c
    rw [actualOldNativeConstructedFlatMatrixApply432]
    simp only [actualOldNativeConstructedFlatRowLinear432,if_true,LinearMap.smul_apply,LinearMap.comp_apply,
      smul_eq_mul,actualOldRecordRootedLinearMapApply432,actualOldNativeActiveGaugeColorLinearApply432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeConstructedFlatMeasuredReceipt432
