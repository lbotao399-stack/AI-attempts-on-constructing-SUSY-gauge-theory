import XuGap.CellPairs
import XuGap.TimeWaves
import XuGap.ActualDilatedSpectrum
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap
def actualUnitClamp (j:ℕ) (x:ℝ):ℝ:=max (j:ℝ) (min ((j:ℝ)+1) x)
theorem actualUnitClamp_mem (j:ℕ) (x:ℝ):actualUnitClamp j x∈Icc (j:ℝ) (j+1):=by
  constructor
  · exact le_max_left _ _
  · unfold actualUnitClamp; exact max_le (by linarith) (min_le_left _ _)
theorem actualUnitClamp_error (j:ℕ) (x y:ℝ) (hy:y∈Icc (j:ℝ) (j+1)):
    |actualUnitClamp j x-y|≤|x-y|:=by
  unfold actualUnitClamp
  rcases le_total x (j:ℝ) with hx|hx
  · rw [max_eq_left ((min_le_right _ _).trans hx),abs_of_nonpos (sub_nonpos.mpr hy.1),abs_of_nonpos (sub_nonpos.mpr (hx.trans hy.1))]
    linarith
  rcases le_total x ((j:ℝ)+1) with h|h
  · rw [min_eq_right h,max_eq_right hx]
  · rw [min_eq_left h,max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr hy.2),abs_of_nonneg (sub_nonneg.mpr (hy.2.trans h))]
    linarith
theorem actualTimePhase_cont_left (t:ℝ):Continuous (fun z:ℝ=>timePhase z t):=by
  unfold timePhase
  fun_prop
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
 (j:ℕ) (g:BandGrid (j+1:ℝ))
def actualUnitStepSymbol (n:ℕ) (t:ℝ) (p:FourMomentum):ℂ:=
  timePhase (actualUnitClamp j ((g.q n) p).1) t * sliceSymbol j p
def actualUnitWaveSymbol (t:ℝ) (p:FourMomentum):ℂ:=timePhase p.1 t * sliceSymbol j p
theorem actualUnitStepSymbol_bounded (n:ℕ) (t:ℝ):BoundedSymbol (actualUnitStepSymbol j g n t):=by
  refine ⟨?_,1,fun p=>?_⟩
  · unfold actualUnitStepSymbol
    exact ((actualTimePhase_cont_left t).measurable.comp ((measurable_const.max
      (measurable_const.min (measurable_fst.comp (g.q n).measurable))))).mul (slice_bounded j).1
  · unfold actualUnitStepSymbol;rw [norm_mul,timePhase_norm,one_mul];exact slice_unit _ _
theorem actualUnitWaveSymbol_bounded (t:ℝ):BoundedSymbol (actualUnitWaveSymbol j t):=by
  refine ⟨?_,1,fun p=>?_⟩
  · unfold actualUnitWaveSymbol
    exact (((actualTimePhase_cont_left t).measurable.comp measurable_fst)).mul (slice_bounded j).1
  · unfold actualUnitWaveSymbol;rw [norm_mul,timePhase_norm,one_mul];exact slice_unit _ _
def actualUnitCell (n:ℕ) (i:(g.q n).range) (p:FourMomentum):ℂ:=
  spectralEvent ((g.q n) ⁻¹' {i.val}) p*sliceSymbol j p
theorem actualUnitCell_bounded (n:ℕ) (i:(g.q n).range):BoundedSymbol (actualUnitCell j g n i):=
  (spectralEvent_bounded ((g.q n).measurableSet_fiber _)).product (slice_bounded j)
def actualUnitSimpleEnergy:SimpleEnergy H j where
  size n:=Fintype.card (g.q n).range
  value n i:=if h:i<Fintype.card (g.q n).range then
    actualUnitClamp j (((Fintype.equivFin (g.q n).range).symm ⟨i,h⟩).val).1 else j
  interval n i:=by
    split
    · exact actualUnitClamp_mem _ _
    · exact ⟨le_rfl,by linarith⟩
  proj n i:=if h:i<Fintype.card (g.q n).range then
    S.read (actualUnitCell j g n ((Fintype.equivFin (g.q n).range).symm ⟨i,h⟩)) else 0
theorem actualUnitSimpleEnergy_expand (n:ℕ) (t:ℝ):
    (actualUnitSimpleEnergy S j g).wave n t=S.read (actualUnitStepSymbol j g n t):=by
  classical
  let z (i:(g.q n).range):ℂ:=timePhase (actualUnitClamp j i.val.1) t
  let u (i:(g.q n).range) (p:FourMomentum):ℂ:=z i*actualUnitCell j g n i p
  have hu (i:(g.q n).range):BoundedSymbol (u i):=
    BoundedSymbol.product (f:=fun _=>z i) ⟨measurable_const,1,fun _=>(timePhase_norm _ _).le⟩ (actualUnitCell_bounded j g n i)
  have he:actualUnitStepSymbol j g n t=fun p=>∑ i:(g.q n).range,u i p:=by
    funext p
    let i:(g.q n).range:=⟨g.q n p,(g.q n).mem_range_self p⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [actualUnitStepSymbol,actualUnitCell,i,z,u,spectralEvent]
    · intro k _ hk
      have h:g.q n p≠k.val:=fun he=>hk (Subtype.ext he.symm)
      simp [u,actualUnitCell,spectralEvent,h]
  rw [he,(S.sum_read _ _ hu).2]
  simp_rw [u,S.scale _ (actualUnitCell_bounded j g n _)]
  unfold SimpleEnergy.wave
  rw [Finset.sum_range]
  refine Eq.trans ?_ ((Fintype.equivFin (g.q n).range).symm.sum_comp
    (fun i:(g.q n).range=>z i • S.read (actualUnitCell j g n i)))
  apply Finset.sum_congr rfl
  intro i _
  have hi:i.val<Fintype.card (g.q n).range:=i.isLt
  simp only [actualUnitSimpleEnergy,dif_pos hi]
  rfl
#print axioms XuGap.actualTimePhase_cont_left
#print axioms XuGap.actualUnitClamp_mem
#print axioms XuGap.actualUnitClamp_error
#print axioms XuGap.actualUnitStepSymbol_bounded
#print axioms XuGap.actualUnitWaveSymbol_bounded
#print axioms XuGap.actualUnitCell_bounded
#print axioms XuGap.actualUnitSimpleEnergy
#print axioms XuGap.actualUnitSimpleEnergy_expand
end XuGap
