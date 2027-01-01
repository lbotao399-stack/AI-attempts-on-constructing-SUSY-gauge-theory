import ActualOldNativeConstructedFlatSupportRebound432
import ActualOldNativeCurvatureGaugeFlatDeltaRebound432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq Col:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldNativeActiveGaugeColorSingleAt432
    (g:Site N.val→SU2)(q:Col)(hq:q∈(Win).active)(c:Fin 3):
    actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c (Pi.single q 1) q.1=
      adjColor (g q.1.1) c q.2:=by
  rw [actualOldNativeActiveGaugeColorLinearApply432]
  unfold actualOldNativeActiveColorCochain432 actualOldLocalGaugeRotateVector432
  have ha:(q.1,c)∈(Win).active:=actualOldNativeActiveColorComplete432 N M L sites r tree q.1 q.2 c hq
  simp only [ha,if_true]
  rw [Finset.sum_eq_single q.2]
  · simp [Pi.single_apply]
  · intro b hb hne
    have h:(q.1,b)≠q:=fun he=>hne (congrArg Prod.snd he)
    simp [Pi.single_apply,h]
  · simp

theorem actualOldNativeGaugeTangentActiveExpansion432
    (g:Site N.val→SU2)(q:Col)(hq:q∈(Win).active)(e:Link N.val):
    actualOldJetGaugeTangent432 g (oneStoredColor q.1 q.2) e=
      ∑c:Fin 3,(actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c
        (Pi.single q 1) e:ℂ) • colorBasis c:=by
  by_cases h:e=q.1
  · subst e
    simp only [actualOldJetGaugeTangent432,oneStoredColor,if_true]
    rw [fund_inv,adjoint_expand]
    apply Finset.sum_congr rfl
    intro c _
    rw [actualOldNativeActiveGaugeColorSingleAt432 N M L sites r tree g q hq c]
  · simp only [actualOldJetGaugeTangent432,oneStoredColor,h,if_false,mul_zero,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro c _
    rw [actualOldNativeActiveGaugeColorSingleOutside432 N M L sites r tree g c q e h]
    simp

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaugeTangentActiveExpansion432
