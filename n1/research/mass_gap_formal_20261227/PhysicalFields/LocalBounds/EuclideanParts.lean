import LocalBounds.EuclideanFlux
import LocalBounds.EuclideanInduction
/-! Read physical tests at dyadic radii. The unscaled profile
is fixed before taking the eventual Ward or derivative identity.
Its derivative is evaluated at the same radius, with the inverse
radius dictated by the chain rule. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {R : RotationFields V} {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {L : shellReadings euAnnulus V I} {P : Separated I V} {move : I → I} {κ : ℂ}

def Compose.euFieldD (R : RotationFields V) (i : euIndex) : Module.End ℂ V :=
  if i.1 then R.d i.2 else R.p i.2

def Compose.euParts (R : RotationFields V) (L : shellReadings euAnnulus V I) : Prop :=
  ∀ i g x O j, ∀ᶠ n in atTop,
    L n g (euFieldD R i x) O j = -((euRadius n:ℂ)⁻¹ * L n (euUnitD i g) x O j)

def Compose.euPairAt (L : shellReadings euAnnulus V I) (n : ℕ) (x O : V) (j : I) :
    euAnnulus →ₗ[ℂ] ℂ where
  toFun g := L n g x O j
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem Compose.eu_parts_at (parts : euParts R L) (i : euIndex) (h : euFamilies)
    (x O : V) (j : I) : ∀ᶠ n in atTop,
    euRead L n h (euFieldD R i x) O j = -euRead L n (euTestD i h) x O j := by
  let X := fun n => euPairAt L n (euFieldD R i x) O j +
    (euRadius n:ℂ)⁻¹ • ((euPairAt L n x O j).comp (euUnitD i))
  have e : ∀ g, ∀ᶠ n in atTop, X n g = 0 := by
    intro g
    filter_upwards [parts i g x O j] with n hn
    exact add_eq_zero_iff_eq_neg.mpr hn
  filter_upwards [eu_eventual X e h] with n hn
  simp only [euRead,LinearMap.comp_apply,eu_profile_diff,map_smul,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  exact add_eq_zero_iff_eq_neg.mp hn

theorem Compose.eu_parts (parts : euParts R L) :
    shellByParts R euTests (euRead L) := by
  intro i h x O j
  exact (eu_parts_at parts (false,i) h x O j).and (eu_parts_at parts (true,i) h x O j)

theorem Compose.eu_ward {Γ : Module.End ℂ V} (ward : pairWard R Γ move L) :
    pairWard R Γ move (euRead L) := by
  intro h x O j
  let X := fun n => euPairAt L n (R.q x) O j + euPairAt L n (Γ x) (R.q O) j -
    euPairAt L n x O (move j)
  have e : ∀ g, ∀ᶠ n in atTop, X n g = 0 := by
    intro g
    filter_upwards [ward g x O j] with n hn
    exact sub_eq_zero.mpr hn
  filter_upwards [eu_eventual X e h] with n hn
  exact sub_eq_zero.mp hn

#print axioms XuGap.Compose.eu_parts_at
#print axioms XuGap.Compose.eu_parts
#print axioms XuGap.Compose.eu_ward
end XuGap
