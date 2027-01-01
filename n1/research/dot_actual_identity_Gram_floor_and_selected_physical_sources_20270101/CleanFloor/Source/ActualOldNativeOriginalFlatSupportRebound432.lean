import ActualOldNativeOriginalFlatBoundRebound432
import ActualOldNativeConstructedFlatSupportRebound432

/-! Explicit original-output flat matrix support is exact local
physical support, preserved by inverse three-color output
rotation. Outside inactive columns and direct face or same
actual D complete reads, every coefficient is zero. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualGeneratedAffineMask851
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
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldNativeConstructedFineOutside432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(i:Col)(f:RegisteredFace N.val)(c:Fin 3)(q:Col)
    (h:q.1∉actualOldOrdinaryFacePotential432 f∨q∉(Win).active):
    actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ i (h0,.inl (f,0,c)) q=0:=by
  let a:=actualOldNativeActiveGaugeColorLinear432 N M L sites r tree (g i) c (Pi.single q 1)
  have hzero:∀e∈actualOldOrdinaryFacePotential432 f,a e=0:=by
    intro e he
    rcases h with h|h
    · exact actualOldNativeActiveGaugeColorSingleOutside432 N M L sites r tree (g i) c q e (fun heq=>h (heq ▸ he))
    · have hz:=actualOldNativeActiveGaugeColorSingleInactive432 N M L sites r tree (g i) c q h
      exact congrFun hz e
  have hz:=actualOldNativeCurlZeroOutsidePhysicalFace432 N f a hzero
  simp only [actualOldNativeConstructedFlatMatrix432,actualOldNativeConstructedFlatRowLinear432,if_true,
    LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,actualOldCurlLinearMapApply432]
  change Real.sqrt (1/384:ℝ)*Real.sqrt cd*curl a f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=0
  rw [hz,mul_zero]

theorem actualOldNativeConstructedNoiseOutside432
    (hL:0<L)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(i:Col)(b:Link M.val)(c:Fin 3)(q:Col)
    (h:q.1∉actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis∨q∉(Win).active):
    actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ i (h0,.inr (b,c)) q=0:=by
  let a:=actualOldNativeActiveGaugeColorLinear432 N M L sites r tree (g i) c (Pi.single q 1)
  have hzero:∀e∈actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis,a e=0:=by
    intro e he
    rcases h with h|h
    · exact actualOldNativeActiveGaugeColorSingleOutside432 N M L sites r tree (g i) c q e (fun heq=>h (heq ▸ he))
    · have hz:=actualOldNativeActiveGaugeColorSingleInactive432 N M L sites r tree (g i) c q h
      exact congrFun hz e
  have hz:=actualOldNativeRecordRootedZeroOutsideReads432 N L hL (D b) a hzero
  simp only [actualOldNativeConstructedFlatMatrix432,actualOldNativeConstructedFlatRowLinear432,if_true,
    LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,actualOldRecordRootedLinearMapApply432]
  change -Real.sqrt (1/384:ℝ)*Real.sqrt κ*actualFirstRecordRootedBondLinear432 (D b) a=0
  rw [hz,mul_zero]

theorem actualOldNativeOriginalFineOutside432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(i:Col)(f:RegisteredFace N.val)(c:Fin 3)(q:Col)
    (h:q.1∉actualOldOrdinaryFacePotential432 f∨q∉(Win).active):
    actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i (h0,.inl (f,0,c)) q=0:=by
  unfold actualOldNativeConstructedOriginalFlatMatrix432 actualOldLocalOutputGaugeAction432
  apply Finset.sum_eq_zero
  intro d hd
  change adjColor ((g i f.1)⁻¹) c d*
    actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ i (h0,.inl (f,0,d)) q=0
  rw [actualOldNativeConstructedFineOutside432 N M L sites r tree D h0 g cd κ i f d q h,mul_zero]

theorem actualOldNativeOriginalNoiseOutside432
    (hL:0<L)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(i:Col)(b:Link M.val)(c:Fin 3)(q:Col)
    (h:q.1∉actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis∨q∉(Win).active):
    actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i (h0,.inr (b,c)) q=0:=by
  unfold actualOldNativeConstructedOriginalFlatMatrix432 actualOldLocalOutputGaugeAction432
  apply Finset.sum_eq_zero
  intro d hd
  change adjColor ((g i (D b).rootL)⁻¹) c d*
    actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ i (h0,.inr (b,d)) q=0
  rw [actualOldNativeConstructedNoiseOutside432 N M L sites r tree hL D h0 g cd κ i b d q h,mul_zero]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalFineOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalNoiseOutside432
