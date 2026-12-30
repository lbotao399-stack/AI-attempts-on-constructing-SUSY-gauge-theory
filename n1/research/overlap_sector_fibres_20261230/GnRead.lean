import GnGlobalClaim
import DmPoly

/-!
# Synthesis of polynomial sections and their dense physical range
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]

variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
variable {Q : X → Fiber T}

def realize (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) : Code T X →ₗ[ℂ] T.H :=
  Finsupp.linearCombination ℂ (fun a => (g.symm a.1).val (a.2.val T.Ω : T.H))

theorem on_basic (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (A : localPoly T) (f : C(X,ℂ)) :
    realize g (basic f A) = (g.symm f).val (A.val T.Ω : T.H) := by
  rw [basic,realize,Finsupp.linearCombination_single,one_smul]

theorem at_basic (Q : X → Fiber T) (x : X) (A : localPoly T) (f : C(X,ℂ)) :
    letI := (Q x).normed
    letI := (Q x).inner
    evaluate Q x (basic f A) = f x • (Q x).read A := by
  letI := (Q x).normed
  letI := (Q x).inner
  rw [basic,evaluate,Finsupp.linearCombination_single,one_smul]

theorem dense (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (s : Seed T) : DenseRange (realize g) := by
  intro y
  apply closure_mono _ (DominatedState.dense_vac s y)
  rintro _ ⟨A,rfl⟩
  refine ⟨basic 1 A,?_⟩
  rw [on_basic,map_one]
  rfl

theorem generate {P : Code T X → Prop} (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (scale : ∀ (c : ℂ) u, P u → P (c • u))
    (gen : ∀ (f : C(X,ℂ)) (A : localPoly T), P (basic f A)) (u : Code T X) : P u := by
  induction u using Finsupp.induction_linear with
  | zero => exact zero
  | add u v i j => exact add u v i j
  | single a c =>
    obtain ⟨f,A⟩ := a
    simpa only [basic,Finsupp.smul_single,smul_eq_mul,mul_one] using scale c _ (gen f A)

#print axioms SectorIntegral.realize
#print axioms SectorIntegral.on_basic
#print axioms SectorIntegral.at_basic
#print axioms SectorIntegral.dense
#print axioms SectorIntegral.generate
end SectorIntegral
