import XuGap.ActualSmoothUniform
import XuGap.ActualSeminormRegular
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
theorem actualSmoothUniform_regular_ofBands (A:Module.End ℂ S.resolution.smooth)
    (h:∀ m j:ℕ,∃ n:ℕ,∃ C:ℝ,0≤C∧∀ v:S.resolution.smooth,
      S.resolution.pieces.weight m j (A v)≤C*S.resolution.pieces.p n v):
    ActualSeminormRegular S A:=by
  let R:=S.resolution
  letI : UniformSpace R.smooth:=actualSmoothUniform R
  letI : Filter.IsCountablyGenerated (uniformity R.smooth):=actualSmoothUniform_countable R
  letI : TopologicalSpace R.smooth:=(actualSmoothUniform R).toTopologicalSpace
  letI : CompleteSpace R.smooth:=actualSmoothUniform_complete R
  letI : IsUniformAddGroup R.smooth:=isUniformAddGroup_iInf (fun i=>by
    letI : SeminormedAddCommGroup R.smooth:=(R.pieces.p i).toSeminormedAddCommGroup
    infer_instance)
  have hp:WithSeminorms R.pieces.p:=(SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf R.pieces.p).2 rfl
  letI : ContinuousSMul ℂ R.smooth:=hp.continuousSMul
  letI : BaireSpace R.smooth:=@BaireSpace.of_pseudoEMetricSpace_completeSpace R.smooth (actualSmoothUniform R) (actualSmoothUniform_complete R) (actualSmoothUniform_countable R)
  intro m
  let q (j:ℕ):Seminorm ℂ R.smooth:=(R.pieces.weight m j).comp A
  have hq (j:ℕ):Continuous (q j):=by
    obtain ⟨n,C,hC,hb⟩:=h m j
    let c:NNReal:=⟨C,hC⟩
    apply Seminorm.continuous_of_le (q:=c • R.pieces.p n)
    · simpa only [Seminorm.smul_apply,NNReal.smul_def] using (hp.continuous_seminorm n).const_smul C
    · intro v
      exact hb v
  have hb:BddAbove (Set.range q):=by
    rw [Seminorm.bddAbove_range_iff]
    intro v
    exact R.pieces.rapid m (A v)
  have ht:Continuous ((R.pieces.p m).comp A):=by
    have h':=(Seminorm.continuous_iSup q hq hb)
    convert h' using 1
    funext v
    rw [Seminorm.comp_apply,EnergyPieces.p,Seminorm.iSup_apply (R.pieces.bdd m)]
    rw [iSup_apply]
    rfl
  obtain ⟨t,c,_,hc⟩:=Seminorm.bound_of_continuous hp ((R.pieces.p m).comp A) ht
  let n:=t.sup id
  refine ⟨n,(c:ℝ),c.coe_nonneg,fun v=>?_⟩
  have hsup:t.sup R.pieces.p ≤ R.pieces.p n:=by
    apply Finset.sup_le
    intro i hi
    exact fun v=>R.pieces.mono (Finset.le_sup (f:=id) hi) v
  exact (hc v).trans (mul_le_mul_of_nonneg_left (hsup v) c.coe_nonneg)
#print axioms XuGap.actualSmoothUniform_regular_ofBands
end XuGap
