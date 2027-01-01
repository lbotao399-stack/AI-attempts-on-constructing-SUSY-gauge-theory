import ActualOldNativeGaugeFaceCurlExpansionRebound432
import ActualOldNativeOriginalFlatBoundRebound432

/-! Actual selected direct identity fine row numeric delta in
the original full coefficient basis. Exact active unit-column
gauge input and original output flat reference; the actual
weak-field receipt only on its four physical stored reads. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq Col:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

set_option maxHeartbeats 1200000 in
theorem actualOldNativeSelectedFineNumericDelta432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(U:Config N.val)(cd κ:ℝ)
    (i:Col)(f:RegisteredFace N.val)(c:Fin 3)(q:Col)(hq:q∈(Win).active)(ε:ℝ)(hε:0≤ε)
    (h:∀l∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
      ‖fundamental (actualOldJetGaugeField432 (g i) U l)-1‖≤ε ∧
      ‖fundamental ((actualOldJetGaugeField432 (g i) U l)⁻¹)-1‖≤ε):
    |Real.sqrt (1/384:ℝ)*Real.sqrt cd*
      actualNativeCurvatureJet U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c-
      actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i
        (h0,.inl (f,0,c)) q|≤Real.sqrt (1/384:ℝ)*Real.sqrt cd*(16*ε):=by
  let a:=fun d:Fin 3=>actualOldNativeActiveGaugeColorLinear432 N M L sites r tree (g i) d (Pi.single q 1)
  let μ:=orderedFaceAxis f.2 0
  let ν:=orderedFaceAxis f.2 1
  let t:=Real.sqrt (1/384:ℝ)*Real.sqrt cd
  have hd:=actualOldNativeCurvatureGaugeFlatDelta432 U (g i) f.1 μ ν q.1 q.2 c ε hε h
  have he:=actualOldGaugeFaceCurlExpansion432
    (actualOldJetGaugeTangent432 (g i) (oneStoredColor q.1 q.2)) a f.1 μ ν
    (actualOldNativeGaugeTangentActiveExpansion432 N M L sites r tree (g i) q hq)
  rw [he,actualOldGaugeCurlOutputColor432] at hd
  have hflat:actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i
        (h0,.inl (f,0,c)) q=t*∑d:Fin 3,adjColor ((g i f.1)⁻¹) c d*curl (a d) f.1 μ ν:=by
    unfold actualOldNativeConstructedOriginalFlatMatrix432 actualOldLocalOutputGaugeAction432
    simp only [actualOldNativeConstructedFlatMatrix432,actualOldNativeConstructedFlatRowLinear432,if_true,
      LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,actualOldCurlLinearMapApply432]
    change (∑d:Fin 3,adjColor ((g i f.1)⁻¹) c d*(t*curl (a d) f.1 μ ν))=_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hflat]
  change |t*actualNativeCurvatureJet U f.1 μ ν q.1 q.2 c-
    t*∑d:Fin 3,adjColor ((g i f.1)⁻¹) c d*curl (a d) f.1 μ ν|≤t*(16*ε)
  rw [←mul_sub,abs_mul,abs_of_nonneg (by dsimp [t]; positivity)]
  exact mul_le_mul_of_nonneg_left hd (by dsimp [t]; positivity)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFineNumericDelta432
