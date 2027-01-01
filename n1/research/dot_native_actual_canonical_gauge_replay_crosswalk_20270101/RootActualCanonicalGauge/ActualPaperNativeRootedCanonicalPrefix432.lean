import ActualPaperNativeRootedLocusIndependent432
import ActualPaperNativeRootedIonicMintPrefix432
import YM.CF.Tap.Mantel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Literal Stage.API transverse/gaugeTest/waveTest at the actual
original rooted initial arrays. The native Mind submodule is the
literal Song.Agape source prefix; original Stage.API coimport is
separate. The gauge proof establishes all real directions, so does
not rely on a special test normalization or arbitrary vacuum input. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.CF.Scroll YM.CF.Tap YM.CF.Rush YM.CF.SU YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.Bloch YM.Laurent Matrix Finset Filter
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Side}

theorem actualPaperRootedScalarFlatSmooth432(c:Clip)(β:ℝ)(X:Hub n):
    ContDiff ℝ 2 (fun a:tangD n=>actualPaperNativeRootedScalar432 c β X (increment 1 a)):=by
  unfold actualPaperNativeRootedScalar432
  apply ContDiff.sum
  intro i _
  by_cases hi:touched i=X.val.2
  · simp only [if_pos hi]
    have hi2:ContDiff ℝ 2 (residual SU.group i ∘ increment (1:Pane n)):=
      (residual_smooth i (1:Pane n)).of_le (by simp)
    change ContDiff ℝ 2 (actualPaperNativeResidualCoeff432 c β i •
      (residual SU.group i ∘ increment (1:Pane n)))
    exact ContDiff.const_smul (actualPaperNativeResidualCoeff432 c β i) hi2
  · simp only [if_neg hi]
    exact contDiff_const

theorem actualPaperRootedScalarLineHessian432(c:Clip)(β:ℝ)(X:Hub n)(v:tangD n):
    iteratedDeriv 2 (fun t:ℝ=>actualPaperNativeRootedScalar432 c β X (increment 1 (t • v))) 0=0:=by
  let f:tangD n→ℝ:=fun a=>actualPaperNativeRootedScalar432 c β X (increment 1 a)
  let J:ℝ→L[ℝ] tangD n:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hf:ContDiff ℝ 2 f:=actualPaperRootedScalarFlatSmooth432 c β X
  change iteratedDeriv 2 (f ∘ J) 0=0
  rw [iteratedDeriv_eq_iteratedFDeriv,J.iteratedFDeriv_comp_right hf _ le_rfl]
  rw [map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h:(fun _ : Fin 2=>J (1:ℝ))=![v,v]:=by
    funext i
    fin_cases i <;> simp [J]
  rw [h]
  exact actualPaperNativeRootedHessian432 c β X v v

theorem actualPaperNativeAllPingNearFlat432(b:BudgetPoint)(v:tangD n):
    ∀ᶠ t:ℝ in 𝓝 0,∀ X:Hub n,pingS b.threshold X.val.2 (increment 1 (t • v)):=by
  have hI:Continuous (fun t:ℝ=>increment (1:Pane n) (t • v)):=by
    apply continuous_pi
    intro e
    change Continuous (fun t:ℝ=>SU.group.lieExp (t • v e) * (1:SU.E))
    exact (SU.group.lieExp_cont.comp (continuous_id.smul continuous_const)).mul continuous_const
  have hface(p:Face (Per (More n))):
      ∀ᶠ t:ℝ in 𝓝 0, SU.group.chord (faceValue (increment (1:Pane n) (t • v)) p)<b.threshold:=by
    have hC:Continuous (fun t:ℝ=>SU.group.chord
        (faceValue (increment (1:Pane n) (t • v)) p)):=by
      have hT:Continuous (fun U:Pane n=>travel U p.1 (square p.2.val.1 p.2.val.2)):=
        continuous_travel (square p.2.val.1 p.2.val.2) p.1
      exact SU.group.continuous_chord.comp (hT.comp hI)
    have hzero:SU.group.chord (faceValue (increment (1:Pane n) ((0:ℝ) • v)) p)<b.threshold:=by
      simpa [increment,Lattice.faceValue,travel,square,oriented] using b.threshold_pos
    exact hC.continuousAt.eventually (gt_mem_nhds hzero)
  filter_upwards [Filter.eventually_all.mpr hface] with t ht
  intro X p _
  exact ht p

theorem actualPaperNativeRootedGaugeDirectionalZero432(c:Clip)(β:ℝ)(b:BudgetPoint)(v:tangD n):
    iteratedDeriv 2 (fun t:ℝ=>(pane (exponentL b
      (actualPaperNativeLocusRegArray432 c β) (increment 1 (t • v)))).re) 0=0:=by
  let f:Hub n→ℝ→ℝ:=fun X t=>actualPaperNativeRootedScalar432 c β X (increment 1 (t • v))
  have he:(fun t:ℝ=>(pane (exponentL b
      (actualPaperNativeLocusRegArray432 c β) (increment 1 (t • v)))).re)=ᶠ[𝓝 0]
      fun t=>∑X:Hub n,f X t:=by
    filter_upwards [actualPaperNativeAllPingNearFlat432 b v] with t ht
    unfold exponentL numbE
    have hP:(∑ i:Hub n,Set.indicator {U|pingS b.threshold i.val.2 U}
      (actualPaperNativeLocusRegArray432 c β i) (increment 1 (t • v)))=
        ∑ i:Hub n,actualPaperNativeLocusRegArray432 c β i (increment 1 (t • v)):=by
      apply Finset.sum_congr rfl
      intro X _
      rw [Set.indicator_of_mem (ht X)]
    rw [hP]
    have hs:(∑ i:Hub n,actualPaperNativeLocusRegArray432 c β i (increment 1 (t • v)))=
        hollow ((∑ i:Hub n,f i t:ℝ):ℂ):=by
      rw [actualPaperNativeHollowAlg432,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact actualPaperNativeMoldAlg432 n (f i t)
    rw [hs,actualPaperNativeHollowPane432,Complex.ofReal_re]
  rw [he.iteratedDeriv_eq 2]
  rw [iteratedDeriv_fun_sum (I:=Finset.univ)]
  · apply Finset.sum_eq_zero
    intro i _
    exact actualPaperRootedScalarLineHessian432 c β i v
  · intro i _
    let J:ℝ→L[ℝ] tangD n:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hi:=actualPaperRootedScalarFlatSmooth432 (n:=n) c β i
    exact (hi.comp (J.contDiff)).contDiffAt

end
end Paper
#print axioms Paper.actualPaperRootedScalarLineHessian432
#print axioms Paper.actualPaperNativeAllPingNearFlat432
#print axioms Paper.actualPaperNativeRootedGaugeDirectionalZero432
