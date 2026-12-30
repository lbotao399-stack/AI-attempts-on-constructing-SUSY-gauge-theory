import SelectedSector.ParitySplit

/-! Two real-linear formulas on the homogeneous subspaces
determine a real algebra homomorphism once the four products agree. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {A : Type*} [Ring A] [Algebra ℝ A] (d : A) {B : Type*} [Ring B] [Algebra ℝ B]
variable (f : Bool → A →ₗ[ℝ] B)

def stripeLift : A →ₗ[ℝ] B where
  toFun x := f false ((2:ℝ)⁻¹ • (x + d*x*d)) + f true ((2:ℝ)⁻¹ • (x - d*x*d))
  map_add' := by
    intro x y
    rw [mul_add,add_mul,add_add_add_comm x y,show x+y-(d*x*d+d*y*d)=x-d*x*d+(y-d*y*d) by abel]
    simp only [smul_add,map_add]
    abel
  map_smul' := by
    intro t x
    simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,← smul_add,← smul_sub]
    rw [smul_comm (2:ℝ)⁻¹ t,smul_comm (2:ℝ)⁻¹ t]
    simp only [map_smul,smul_add,map_add]

theorem stripe_lift (hd : d*d = 1) {p : Bool} {x : A} (hx : x ∈ stripe d p) :
    stripeLift d f x = f p x := by
  change d*x = if p then -(x*d) else x*d at hx
  have h : (2:ℝ)⁻¹ • (x+x) = x := by rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  change f false ((2:ℝ)⁻¹ • (x + d*x*d)) + f true ((2:ℝ)⁻¹ • (x - d*x*d)) = f p x
  rw [hx]
  cases p <;> simp [neg_mul,mul_assoc,hd,h]

def stripeHom (hd : d*d = 1) (one : f false 1 = 1)
    (prod : ∀ p q, ∀ x ∈ stripe d p, ∀ y ∈ stripe d q, f (xor p q) (x*y) = f p x * f q y) :
    A →ₐ[ℝ] B :=
  AlgHom.ofLinearMap (stripeLift d f) ((stripe_lift d f hd (stripe_one d)).trans one) (by
    have mult {p q : Bool} {x y : A} (hx : x ∈ stripe d p) (hy : y ∈ stripe d q) :
        stripeLift d f (x*y) = stripeLift d f x * stripeLift d f y := by
      rw [stripe_lift d f hd (stripe_product d hx hy),stripe_lift d f hd hx,
        stripe_lift d f hd hy,prod _ _ _ hx _ hy]
    intro x y
    obtain ⟨a,ha,b,hb,rfl⟩ := stripe_split d hd x
    obtain ⟨c,hc,e,he,rfl⟩ := stripe_split d hd y
    simp only [add_mul,mul_add,map_add,mult ha hc,mult ha he,mult hb hc,mult hb he])

#print axioms XuGap.SelectedSector.stripeLift
#print axioms XuGap.SelectedSector.stripe_lift
#print axioms XuGap.SelectedSector.stripeHom
end XuGap.SelectedSector
