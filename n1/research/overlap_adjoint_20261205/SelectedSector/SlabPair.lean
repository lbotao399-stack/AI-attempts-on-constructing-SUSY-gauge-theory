import SelectedSector.ChiralSlab

/-! Integration over either unit-mass slab preserves the scalar.
This applies to the actual placed finite tests at any fixed width
after the cutoff and period limits, without continuing a word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}

theorem vacuum_average {ι : Type} (M : ι → OriginalU06HeatFamily851 S)
    (h k : ℕ) (a : Node ι) (u v : H) (e : ∀ x : Momentum, ⟪u,a.shifted M h x v⟫_ℂ = ξ) :
    ⟪u,slabSmear M h a k v⟫_ℂ = ξ := by
  let b := narrow (originalWordHeatTime_pos851 h) k
  rw [slabSmear,←integral_inner (slab_integrable _ _ _ _ _)]
  have h₁ : (∫ x : Momentum, b.normed volume x • ξ) = ξ := by
    rw [integral_smul_const,b.integral_normed,one_smul]
  refine Eq.trans ?_ h₁
  apply integral_congr_ae
  filter_upwards with x
  rw [←Complex.coe_smul,inner_smul_right,e,←smul_eq_mul,Complex.coe_smul]

theorem Primary.slab_pair (hc : Chiral R.fields i) (hv : PairValue R.fields i ξ)
    (h k : ℕ) (a b : Node (Bool × W)) (ha : a.i = i) (hb : b.i = i) :
    ⟪(R.Ω:H),slabWord R.M h k R.Ω [a,b]⟫_ℂ = ξ := by
  simp only [slabWord]
  apply vacuum_average
  intro x
  rw [←ContinuousLinearMap.adjoint_inner_left]
  apply vacuum_average
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact R.shifted_pair hc hv h a b ha hb x y

variable {D₁ K : Type*} {p : Filter D₁} {c : D₁ → Filter K}
    {f : D₁ → K → List (Insert (Bool × W)) → ℂ}

theorem Primary.euclidean_pair (u : SlabLimits R.M R.Ω p c f)
    (hc : Chiral R.fields i) (hv : PairValue R.fields i ξ)
    (h k : ℕ) (a b : Node (Bool × W)) (ha : a.i = i) (hb : b.i = i) :
    OrderedLimit p c (fun d t => f d t (place h k 0 [a,b])) ξ := by
  have e := u h k [a,b]
  rw [R.slab_pair hc hv h k a b ha hb] at e
  exact e

#print axioms XuGap.SelectedSector.vacuum_average
#print axioms XuGap.SelectedSector.Primary.slab_pair
#print axioms XuGap.SelectedSector.Primary.euclidean_pair
end XuGap.SelectedSector
