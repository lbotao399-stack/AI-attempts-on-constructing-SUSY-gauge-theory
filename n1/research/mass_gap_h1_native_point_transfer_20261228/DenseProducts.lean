import D4Bridge.CountableAngles
import D4Bridge.SampledProducts

/-! Propagate one uniform bound on buffered words from a countable grid. The detector, log-time threshold, exponent and cost are fixed before the grid point is chosen. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E V} {ω : UnitSphere₃}
variable {t₀ : ℝ}
variable {g : ℕ → EquatorTime t₀} {b : Bool} {a w : V} {m : ℕ} {K δ : ℝ}

def productTest (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (b : Bool) (a w : V) (m : ℕ) (K δ : ℝ) (p : EquatorTime t₀) :=
  energyAt Z m (K * Real.exp (-δ*p.2.val))
    (fun u v => orderedSignal C A O p.1.val b a w u v p.2.val)

theorem product_iff_corners (p : EquatorTime t₀) :
    productTest C A O b a w m K δ p ↔ ∀ n, cornerEstimate C A O b a w m K δ p n :=
  (ordered_reading C A O p.1.property b a w p.2.val).criterion Z m _

variable [FiniteDimensional ℂ E]

theorem grid_products (hg : DenseRange g)
    (hc : ∀ j, ContinuousOn (O.c j) (Set.Ici t₀)) :
    (∀ i, productTest C A O b a w m K δ (g i)) ↔
      ∀ p : EquatorTime t₀, productTest C A O b a w m K δ p := by
  constructor
  · intro h p
    exact (product_iff_corners p).mpr fun n =>
      extend_corner hg hc n (fun i => (product_iff_corners (g i)).mp (h i) n) p
  exact fun h i => h (g i)

theorem energy_from_grid (hg : DenseRange g)
    (hc : ∀ j, ContinuousOn (O.c j) (Set.Ici t₀))
    (h : ∀ i, productTest C A O b a w m K δ (g i)) (hω : ω.val 0 = 0) :
    energySignal Z m K δ (orderedSignal C A O ω b a w) := by
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact (grid_products hg hc).mp h (⟨ω,hω⟩,⟨t,ht⟩)

#print axioms XuGap.NativeSchwartz.productTest
#print axioms XuGap.NativeSchwartz.product_iff_corners
#print axioms XuGap.NativeSchwartz.grid_products
#print axioms XuGap.NativeSchwartz.energy_from_grid
end XuGap.NativeSchwartz
