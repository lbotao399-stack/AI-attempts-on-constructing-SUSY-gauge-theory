import JetProbe
import JtCore

/-!
# Complex free fields before imposing the reality condition on the potential
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01

abbrev Configuration := Fin 4 → VectorField

def exteriorD (A : Configuration) (ρ σ : Fin 4) : VectorField :=
  fun x => partialD ρ (A σ) x - partialD σ (A ρ) x

def potential (A : Configuration) : Prop :=
  (∀ x : R4, ∑ μ, (x μ : ℂ) • A μ x = 0) ∧
  ∀ ν x, ∑ μ, partialD μ (exteriorD A μ ν) x = 0

def spinSolution (A : Configuration) : Prop :=
  ∀ α x, ∑ μ, ∑ β, gammaSpin μ α β • partialD μ (A β) x = 0

def solution (e : Bool) (A : Configuration) : Prop :=
  (∀ μ, ContDiff ℝ ∞ (A μ)) ∧ if e then potential A else spinSolution A

def jet (A : Configuration) (e : Bool) : Factor → ℂ
  | (.curv ds ρ σ,a) => if e then flat ds (exteriorD A ρ σ) 0 a else 0
  | (.gluino ds α,a) => if e then 0 else flat ds (A α) 0 a

theorem partial_zero (μ : Fin 4) : partialD μ (0 : VectorField) = 0 := by
  funext x
  change fderiv ℝ (fun _ : R4 => (0 : Fin 3 → ℂ)) x (Pi.single μ 1) = 0
  rw [fderiv_const_apply]
  rfl

theorem partial_add (μ : Fin 4) {x y : VectorField} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) : partialD μ (x+y) = partialD μ x + partialD μ y := by
  funext p
  simp only [partialD,Pi.add_apply]
  exact congrArg (fun L : R4 →L[ℝ] (Fin 3 → ℂ) => L (Pi.single μ 1))
    (fderiv_add ((hx.differentiable (by simp)) p) ((hy.differentiable (by simp)) p))

theorem smooth_exterior {A : Configuration} (h : ∀ μ,ContDiff ℝ ∞ (A μ)) (ρ σ : Fin 4) :
    ContDiff ℝ ∞ (exteriorD A ρ σ) :=
  (partialD_smooth ρ (h σ)).sub (partialD_smooth σ (h ρ))

theorem exterior_add {A B : Configuration} (h : ∀ μ,ContDiff ℝ ∞ (A μ))
    (g : ∀ μ,ContDiff ℝ ∞ (B μ)) (ρ σ : Fin 4) :
    exteriorD (A + B) ρ σ = exteriorD A ρ σ + exteriorD B ρ σ := by
  funext x
  change partialD ρ (A σ + B σ) x - partialD σ (A ρ + B ρ) x = _
  rw [partial_add ρ (h σ) (g σ),partial_add σ (h ρ) (g ρ)]
  simp only [exteriorD,Pi.add_apply]
  abel

theorem exterior_smul {A : Configuration} (h : ∀ μ,ContDiff ℝ ∞ (A μ)) (c : ℂ) (ρ σ : Fin 4) :
    exteriorD (c • A) ρ σ = c • exteriorD A ρ σ := by
  funext x
  change partialD ρ (fun p => c • A σ p) x - partialD σ (fun p => c • A ρ p) x = _
  rw [partialD_smul c (h σ),partialD_smul c (h ρ)]
  exact (smul_sub _ _ _).symm

theorem flat_add (ds : List (Fin 4)) {x y : VectorField} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) : flat ds (x+y) = flat ds x + flat ds y := by
  induction ds using List.reverseRecOn generalizing x y with
  | nil => rfl
  | append_singleton ds μ ih =>
    simp only [flat,List.foldr_append,List.foldr_cons,List.foldr_nil]
    rw [partial_add μ hx hy]
    exact ih (partialD_smooth μ hx) (partialD_smooth μ hy)

theorem flat_smul (ds : List (Fin 4)) {x : VectorField} (hx : ContDiff ℝ ∞ x)
    (c : ℂ) : flat ds (c • x) = c • flat ds x := by
  induction ds using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton ds μ ih =>
    have ht : partialD μ (c • x) = c • partialD μ x := partialD_smul c hx μ
    simp only [flat,List.foldr_append,List.foldr_cons,List.foldr_nil,ht]
    exact ih (partialD_smooth μ hx)

#print axioms LinearJets.Configuration
#print axioms LinearJets.exteriorD
#print axioms LinearJets.potential
#print axioms LinearJets.spinSolution
#print axioms LinearJets.solution
#print axioms LinearJets.jet
#print axioms LinearJets.partial_zero
#print axioms LinearJets.partial_add
#print axioms LinearJets.smooth_exterior
#print axioms LinearJets.exterior_add
#print axioms LinearJets.exterior_smul
#print axioms LinearJets.flat_add
#print axioms LinearJets.flat_smul
end LinearJets
