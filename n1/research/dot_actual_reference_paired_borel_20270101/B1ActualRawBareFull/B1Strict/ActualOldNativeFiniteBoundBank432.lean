import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
/-! Elementary fixed-finite-roster boundedness bookkeeping. No uniform
lattice bound is asserted. Exact continuous compact reads and finite
sums/products retain their literal integrands. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {X E:Type} [NormedAddCommGroup E]
def actualFiniteBounded432 (f:X→E):Prop:=∃ C:ℝ,0≤C∧∀ x,‖f x‖≤C
theorem actualFiniteBoundedConst432 (c:E):actualFiniteBounded432 (fun _:X=>c):=
  ⟨‖c‖,norm_nonneg _,fun _=>le_rfl⟩
theorem actualFiniteBoundedComp432 {Y:Type}(f:X→E)(g:Y→X)(hf:actualFiniteBounded432 f):
    actualFiniteBounded432 (f∘g):=by
  obtain ⟨C,hC,hf⟩:=hf
  exact ⟨C,hC,fun y=>hf (g y)⟩
theorem actualFiniteBoundedAdd432(f g:X→E)(hf:actualFiniteBounded432 f)(hg:actualFiniteBounded432 g):
    actualFiniteBounded432 (fun x=>f x+g x):=by
  obtain ⟨C,hC,hf⟩:=hf
  obtain ⟨D,hD,hg⟩:=hg
  exact ⟨C+D,add_nonneg hC hD,fun x=>(norm_add_le _ _).trans (add_le_add (hf x) (hg x))⟩
theorem actualFiniteBoundedSub432(f g:X→E)(hf:actualFiniteBounded432 f)(hg:actualFiniteBounded432 g):
    actualFiniteBounded432 (fun x=>f x-g x):=by
  obtain ⟨C,hC,hf⟩:=hf
  obtain ⟨D,hD,hg⟩:=hg
  exact ⟨C+D,add_nonneg hC hD,fun x=>(norm_sub_le _ _).trans (add_le_add (hf x) (hg x))⟩
theorem actualFiniteBoundedMul432 {R:Type}[NormedRing R](f g:X→R)(hf:actualFiniteBounded432 f)(hg:actualFiniteBounded432 g):
    actualFiniteBounded432 (fun x=>f x*g x):=by
  obtain ⟨C,hC,hf⟩:=hf
  obtain ⟨D,hD,hg⟩:=hg
  exact ⟨C*D,mul_nonneg hC hD,fun x=>(norm_mul_le _ _).trans
    (mul_le_mul (hf x) (hg x) (norm_nonneg _) hC)⟩
theorem actualFiniteBoundedIte432 (p:X→Prop)[DecidablePred p](f g:X→E)
    (hf:actualFiniteBounded432 f)(hg:actualFiniteBounded432 g):
    actualFiniteBounded432 (fun x=>if p x then f x else g x):=by
  obtain ⟨C,hC,hf⟩:=hf
  obtain ⟨D,hD,hg⟩:=hg
  refine ⟨max C D,le_trans hC (le_max_left _ _),fun x=>?_⟩
  by_cases hx:p x
  · simpa only [hx,if_true] using (hf x).trans (le_max_left C D)
  · simpa only [hx,if_false] using (hg x).trans (le_max_right C D)
theorem actualFiniteBoundedSum432 {I:Type}[Fintype I](f:I→X→E)(hf:∀ i,actualFiniteBounded432 (f i)):
    actualFiniteBounded432 (fun x=>∑ i,f i x):=by
  classical
  choose C hC h using hf
  exact ⟨∑i,C i,Finset.sum_nonneg (fun i _=>hC i),fun x=>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>h i x)⟩
theorem actualFiniteBoundedProd432 {I R:Type}[Fintype I][NormedCommRing R][NormOneClass R](f:I→X→R)
    (hf:∀ i,actualFiniteBounded432 (f i)):
    actualFiniteBounded432 (fun x=>∏ i,f i x):=by
  classical
  choose C hC h using hf
  exact ⟨∏i,C i,Finset.prod_nonneg (fun i _=>hC i),fun x=>
    (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod (fun i _=>norm_nonneg _) (fun i _=>h i x))⟩
theorem actualFiniteBoundedCompact432 {Y:Type}[TopologicalSpace Y][CompactSpace Y](f:Y→E)(hf:Continuous f):
    actualFiniteBounded432 f:=by
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun y=>(hC y (Set.mem_univ y)).trans (le_max_left _ _)⟩
theorem actualFiniteBoundedIntegrable432 [MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (f:X→E)(hf:StronglyMeasurable f)(h:actualFiniteBounded432 f):Integrable f μ:=by
  obtain ⟨C,_,h⟩:=h
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFiniteBoundedCompact432
#print axioms Step17Source.Occupied.Marked.actualFiniteBoundedIntegrable432
