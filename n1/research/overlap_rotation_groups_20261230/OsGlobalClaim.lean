import GoT.Defs

/-!
# A local group law near the identity extends uniquely across a simply connected domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def LocalProduct {G K : Type} [Group G] [TopologicalSpace G] [Group K] (f : G → K) : Prop :=
  ∀ᶠ p : G × G in 𝓝 (1,1), f (p.1 * p.2) = f p.1 * f p.2

def LocalCriterion : Prop :=
  ∀ {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group K]
    {f : G → K} {N : Set G}, N ∈ 𝓝 1 →
    (∀ a ∈ N, ∀ b ∈ N, a*b ∈ N → f (a*b) = f a * f b) → LocalProduct f

def GlobalClaim : Prop :=
  ∀ {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SimplyConnectedSpace G] [LocPathConnectedSpace G] [Group K] {f : G → K},
    LocalProduct f → ∃! F : G →* K, (fun x => F x) =ᶠ[𝓝 1] f

def LorentzClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : SL2 → H ≃ₗᵢ[ℂ] H}, LocalProduct f →
    (∀ v, ContinuousAt (fun A => f A v) 1) →
    ∃! F : SL2 →* (H ≃ₗᵢ[ℂ] H),
      (fun A => F A) =ᶠ[𝓝 1] f ∧ ∀ v, Continuous (fun A => F A v)

#print axioms OsReflection.LocalProduct
#print axioms OsReflection.LocalCriterion
#print axioms OsReflection.GlobalClaim
#print axioms OsReflection.LorentzClaim
end OsReflection
