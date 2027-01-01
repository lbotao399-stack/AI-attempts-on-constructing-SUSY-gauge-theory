import ActualPrePointOverlap432
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact physical tensor-test normalization, not a joint
auxiliary measure: the bump is the product of the one-position
smooth compact profiles on the actual selected word. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualCompactTensorBump {k : ℕ} (x : Fin k→Space)
    (s : Set (Fin k→Space)) (hs : s∈𝓝 x) :
    ∃ (g : Fin k→Test) (ρ : (Fin k→Space)→ℝ),
      (∀ i,HasCompactSupport (g i)) ∧
      Integrable ρ ∧ (∀ y,0≤ρ y) ∧ (∀ y,y∉s→ρ y=0) ∧
      (∫ y,ρ y)=1 ∧ tsupport ρ ⊆ s ∧
      (∀ y, (∏ i,g i (y i))=(ρ y:ℂ)) := by
  classical
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let b (i : Fin k) : ContDiffBump (x i) := ⟨r/4,r/2,by positivity,by linarith⟩
  let f (i : Fin k) (y : Space) : ℝ := (b i).normed volume y
  have hcompact (i : Fin k) : HasCompactSupport (fun y=>((f i y:ℝ):ℂ)) :=
    (b i).hasCompactSupport_normed.comp_left (g:=Complex.ofReal) (by simp)
  have hsmooth (i : Fin k) : ContDiff ℝ ∞ (fun y=>((f i y:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (b i).contDiff_normed
  let g (i : Fin k) : Test := (hcompact i).toSchwartzMap (hsmooth i)
  let ρ (y : Fin k→Space) := ∏ i,f i (y i)
  have hρi (i : Fin k) : Integrable (f i) := (b i).integrable_normed
  refine ⟨g,ρ,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact hcompact i
  · exact Integrable.fintype_prod hρi
  · intro y
    exact Finset.prod_nonneg fun i _=>(b i).nonneg_normed _
  · intro y hy
    by_contra h
    apply hy
    apply hsub
    apply (dist_pi_lt_iff hr).2
    intro i
    have hne : f i (y i)≠0 :=
      (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
    have hm : y i ∈ Function.support ((b i).normed volume) := hne
    rw [ContDiffBump.support_normed_eq,Metric.mem_ball] at hm
    exact hm.trans (by change r/2<r; linarith)
  · rw [ρ,integral_fintype_prod_volume_eq_prod]
    simp only [f,ContDiffBump.integral_normed,Finset.prod_const_one]
  · have hsup : Function.support ρ ⊆ Metric.closedBall x (r/2) := by
      intro y hy
      apply (dist_pi_le_iff (by positivity : 0≤r/2)).2
      intro i
      have hne : f i (y i)≠0 :=
        (Finset.prod_ne_zero_iff.mp hy) i (Finset.mem_univ i)
      have hm : y i ∈ Function.support ((b i).normed volume) := hne
      rw [ContDiffBump.support_normed_eq,Metric.mem_ball] at hm
      exact le_of_lt hm
    have ht : tsupport ρ ⊆ Metric.closedBall x (r/2) :=
      closure_minimal hsup Metric.isClosed_closedBall
    intro y hy
    apply hsub
    exact (ht hy).trans_lt (by linarith)
  · intro y
    change (∏ i,((f i (y i):ℝ):ℂ))=((∏ i,f i (y i):ℝ):ℂ)
    push_cast

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCompactTensorBump

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Actual point-source registration from the one physical W.
Each local strict-time chart is only required to reproduce W on
its compact product tests; full off-diagonal smoothness follows
from the explicit time frames and normalized physical bumps. -/
theorem actualPatchedKernelFromPhysicalReads
    (o : Ops V) (K : Points V) (W : Word V→ℂ)
    (strict : ∀ k v,ContDiffOn ℝ ∞ (fun x=>K k x v) {x | strictTime x})
    (read : ∀ k (n : UnitDirection) (v : Fin k→V)
      (g : Fin k→Test) (ρ : (Fin k→Space)→ℝ),
      (∀ i,HasCompactSupport (g i)) →
      (∀ y,(∏ i,g i (y i))=(ρ y:ℂ)) →
      tsupport ρ ⊆ {y | strictTime (directionChart n y)} →
      Integrable (fun y=>ρ y • actualLocalKernel o K n y v) ∧
      (∫ y,ρ y • actualLocalKernel o K n y v)=
        W (List.ofFn fun i=>(v i,g i))) :
    ∀ k v,ContDiffOn ℝ ∞ (fun y=>actualPatchedKernel o K k y v)
      {y | Function.Injective y} := by
  apply actualPatchedKernelSmooth o K strict
  apply actualChartOverlapFromReads o K strict
  intro k x n m v hn hm s hs
  let sn : Set (Fin k→Space) := {y | strictTime (directionChart n y)}
  let sm : Set (Fin k→Space) := {y | strictTime (directionChart m y)}
  have hsn : sn∈𝓝 x := ((strictTime_open k).preimage
    (directionChart_smooth n).continuous).mem_nhds hn
  have hsm : sm∈𝓝 x := ((strictTime_open k).preimage
    (directionChart_smooth m).continuous).mem_nhds hm
  obtain ⟨g,ρ,hg,hρ,hpos,hzero,hnorm,hsupp,hfactor⟩ :=
    actualCompactTensorBump x (s∩sn∩sm) (inter_mem (inter_mem hs hsn) hsm)
  obtain ⟨hen,hrn⟩ := read k n v g ρ hg hfactor (fun y hy=>(hsupp hy).1.2)
  obtain ⟨hem,hrm⟩ := read k m v g ρ hg hfactor (fun y hy=>(hsupp hy).2)
  refine ⟨ρ,hρ,hpos,?_,hnorm,hen,hem,hrn.trans hrm.symm⟩
  intro y hy
  apply hzero
  intro h
  exact hy h.1.1

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPatchedKernelFromPhysicalReads
