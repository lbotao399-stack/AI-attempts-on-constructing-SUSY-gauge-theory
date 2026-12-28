import XuGap.UniformSlice

/-!
# From a low-energy power on one field to uniform local polynomials

The entire high-energy estimate follows from the original sector
form of the corresponding compact smears.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {p : Bool} {v w : V}

structure LowComponent (C : MultipletChart Z F) (p : Bool) (v : V) (Δ : ℝ) : Prop where
  parity : C.HasParity p v
  weight : 0 ≤ Δ
  low : ∃ K : ℝ, ∀ E : ℝ, 0 < E → E ≤ 1 → ‖C.full v E‖ ≤ K * E^Δ

variable {Δ : ℝ}

theorem LowComponent.growth (d : LowComponent C p v Δ) :
    ∃ K m, FieldGrowth (C.full v) Δ K m := by
  let A := Z.fields.form (C.label p v)
  obtain ⟨K,h⟩ := d.low
  refine ⟨max K (fieldConstant A),fieldDegree A,
    d.weight,(fieldConstant_nonneg A).trans (le_max_right _ _),?_,?_⟩
  · intro E he hh
    exact (h E he hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro E he
  rw [C.single d.parity.1]
  exact (physicalPoint_bound A (zero_le_one.trans he) 0).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem LowComponent.uniform (d : LowComponent C p v Δ) {r : ℝ} (hr : 0 < r) :
    UniformSlice Z r p (magnify Δ (C.full v)) := by
  obtain ⟨K,m,h⟩ := d.growth
  obtain ⟨n,hn⟩ := exists_nat_ge Δ
  refine ⟨max (n+m) (C.degree p v+1),K*2^(n+m)+1,fun e => ?_⟩
  exact d.parity.regular e hr (↑(((e:ℝ)⁻¹)^Δ) : ℂ) (h.magnify_poly hn e)

#print axioms XuGap.LowComponent.growth
#print axioms XuGap.LowComponent.uniform

end XuGap
