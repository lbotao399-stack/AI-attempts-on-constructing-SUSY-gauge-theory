import GaComb
import GaTotal

/-!
# A unique unitary determined by the old compact words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {γ : T.L → T.L}

theorem extension (h : Total T M) (r : Gram T M γ) :
    ∃ A : T.H →ₗᵢ[ℂ] T.H, ∀ l, Allowed T M l →
      A (result T l) = result T (changeLabels T γ l) := by
  let W := {l : List (T.L × Test) // Allowed T M l}
  let x : W → T.H := fun l => result T l.1
  let y : W → T.H := fun l => result T (changeLabels T γ l.1)
  have k : Set.range x = {v | ∃ l, Allowed T M l ∧ v = result T l} := by
    ext v
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l.1,l.2,rfl⟩
    · rintro ⟨l,c,rfl⟩
      exact ⟨⟨l,c⟩,rfl⟩
  have t : Dense ((Submodule.span ℂ (Set.range x)) : Set T.H) := by rwa [k]
  have q (a b : W) : ⟪y a,y b⟫_ℂ = ⟪x a,x b⟫_ℂ := r _ a.2 _ b.2
  obtain ⟨A,e⟩ := isometric_extension t q
  exact ⟨A,fun l c => e ⟨l,c⟩⟩

theorem unitary : UnitaryClaim := by
  intro T M γ h g
  constructor
  · intro r
    obtain ⟨A,m⟩ := extension h r
    have k : Function.Surjective A := fun v =>
      ⟨A (A (A v)),fourth (B := A.toContinuousLinearMap) h g m v⟩
    let G := LinearIsometryEquiv.ofSurjective A k
    refine ⟨G,m,?_⟩
    intro Y q
    have u : Y.toContinuousLinearEquiv.toContinuousLinearMap = A.toContinuousLinearMap :=
      agree_on_words h (fun l c => (q _ c).trans (m _ c).symm)
    exact LinearIsometryEquiv.ext (fun v => DFunLike.congr_fun u v)
  · rintro ⟨G,i,_⟩ l c m k
    rw [← i l c,← i m k,G.inner_map_map]

#print axioms SectorSymmetry.extension
#print axioms SectorSymmetry.unitary
end SectorSymmetry
