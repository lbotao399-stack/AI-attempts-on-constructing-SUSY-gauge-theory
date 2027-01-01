import ActualPaperNativeRootedLocusIndependent432
import ActualPaperNativeOrbitBoundary432

/-! Actual original mask compensation on a finite labelled support roster.
The native original Aura/nextE/coldE/fuelV receiver will use the literal
Aura support map and this identity. We keep the forced negative term
rather than deleting masked constants, and use the actual physical
threshold boundary event. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.Lattice YM.RG YM.Wilson YM.WilsonStartup MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {n:Side}{I:Type*}[Fintype I]

def actualPaperNativeForcedConstantPrice432(b:BudgetPoint)(D:I→Support (More n))(p:I→ℝ)(U:Pane n):ℝ:=
  ∑ i:I,if Disjoint (D i) (flags b.threshold U) then 0 else -p i

def actualPaperNativeColdConstantPrice432(b:BudgetPoint)(D:I→Support (More n))(p:I→ℝ)(U:Pane n):ℝ:=
  ∑ i:I,if pingS b.threshold (D i) U then p i else 0

theorem actualPaperNativeCompensatedConstantPrice432(b:BudgetPoint)(D:I→Support (More n))(p:I→ℝ)(U:Pane n)
    (hEq:∀c:Cell (More n),SU.group.chord (faceValue U c)≠b.threshold):
    (∑ i:I,p i)+actualPaperNativeForcedConstantPrice432 b D p U=
      actualPaperNativeColdConstantPrice432 b D p U:=by
  unfold actualPaperNativeForcedConstantPrice432 actualPaperNativeColdConstantPrice432
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have H:pingS b.threshold (D i) U↔Disjoint (D i) (flags b.threshold U):=
    (actualPaperNativeLocusStrictGoodEq432 _ _ _).trans
      (actualPaperNativeStrictGoodHealthy432 _ _ _ hEq)
  by_cases h:Disjoint (D i) (flags b.threshold U)
  · simp [h,H.mpr h]
  · have hn:¬pingS b.threshold (D i) U:=fun hh=>h (H.mp hh)
    simp [h,hn]

theorem actualPaperNativeCompensatedConstantCipher432(b:BudgetPoint)(D:I→Support (More n))(p:I→ℝ)(U:Pane n)
    (hEq:∀c:Cell (More n),SU.group.chord (faceValue U c)≠b.threshold):
    algebraMap ℝ (Cipher n) (∑ i:I,p i)+
      algebraMap ℝ (Cipher n) (actualPaperNativeForcedConstantPrice432 b D p U)=
      algebraMap ℝ (Cipher n) (actualPaperNativeColdConstantPrice432 b D p U):=by
  rw [←map_add,actualPaperNativeCompensatedConstantPrice432 b D p U hEq]

/-- Same physical original product gauge/depot probability, not a new
gauge law and not a claim for an interacting posterior. -/
theorem actualPaperNativeCompensatedConstantCipherAE432(b:BudgetPoint)(D:I→Support (More n))(p:I→ℝ)
    (ht:b.threshold^2<2):
    ∀ᵐ V:Orbit n ∂city n,
      algebraMap ℝ (Cipher n) (∑ i:I,p i)+
        algebraMap ℝ (Cipher n) (actualPaperNativeForcedConstantPrice432 b D p V.1)=
        algebraMap ℝ (Cipher n) (actualPaperNativeColdConstantPrice432 b D p V.1):=by
  filter_upwards [actualPaperNativeOrbitBoundary432 n b.threshold ht] with V h
  exact actualPaperNativeCompensatedConstantCipher432 b D p V.1 h

end
end Paper
#print axioms Paper.actualPaperNativeCompensatedConstantPrice432
#print axioms Paper.actualPaperNativeCompensatedConstantCipher432
#print axioms Paper.actualPaperNativeCompensatedConstantCipherAE432
