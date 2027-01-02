import TreePaths.Observable

/-! The signed integral and absolute integrability are preserved separately, before normalizing the source family. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}
open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (source center cell root shift)
variable {l m : ℕ} [NeZero l] [NeZero m]
    {x y : Site (l*m)} {z : Site m} (σ : Site m → Equiv.Perm (Fin 4))
open ActualNativeLocalGapRow851 (pathReads stepRead)
variable {e : Link (l*m)} {s : Step}
open PatchGap (gauge)
open TreeSlice (travel)
variable (U : Config (l*m)) {V : Config (l*m)} (odd : l = 2*(l/2)+1)
open MeasureTheory
open scoped ENNReal

theorem by_law {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → ℂ} {g : B → ℂ}
    (hf : Measurable f) (hg : Measurable g) (h : μ.map f = ν.map g) :
    (Integrable f μ ↔ Integrable g ν) ∧ (∫ x, f x ∂μ) = ∫ y, g y ∂ν := by
  have a : AEStronglyMeasurable (id : ℂ → ℂ) (μ.map f) := measurable_id.aestronglyMeasurable
  have b : AEStronglyMeasurable (id : ℂ → ℂ) (ν.map g) := measurable_id.aestronglyMeasurable
  constructor
  · change Integrable (id ∘ f) μ ↔ Integrable (id ∘ g) ν
    rw [← integrable_map_measure a hf.aemeasurable,← integrable_map_measure b hg.aemeasurable,h]
  · exact (integral_map hf.aemeasurable a).symm.trans
      ((congrArg (fun t : Measure ℂ => ∫ y, id y ∂t) h).trans (integral_map hg.aemeasurable b))

include odd in
theorem integral {F : Config (l*m) → ℂ} (b : Measurable F) (a : Invariant l m F) :
    (Integrable F (linkMeasure (l*m)) ↔
      Integrable (F ∘ slice (edges σ l)) (haar (retained (edges σ l)))) ∧
    (∫ U, F U ∂linkMeasure (l*m)) =
      ∫ v, F (slice (edges σ l) v) ∂haar (retained (edges σ l)) :=
  by_law b (b.comp (slice_measurable _)) (push σ odd b a)

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.by_law
#print axioms XuGap.TreePaths.integral
