import ChVOrdered
import ChVCollisions

/-!
# Pointwise chiral factorization at every noncoincident Euclidean configuration
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue
variable {n : ℕ}

theorem formula (s : Seed T) (g : Graded T) (d : ChargeLift.Data T) (u : T.a ≠ 0)
    (b : EnergyBound T) (r : Spin T) {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : Values T E z)
    {B : T.U.BorelCalculus} {D : (E4 → ℂ) → Module.End ℂ T.U.smooth} (j : Realizes B D)
    {V : Fin n → T.L} (c : ∀ i, Chiral T (V i)) (x : Fin n → E4)
    {h : Fin n → Test} (t : ∀ i, ∫ y, h i y = 1)
    {w : T.H} {v : T.U.smooth} (hw : Fixed T w) (hv : Fixed T v) :
    ⟪w,(ordered T D V x h v : T.H)⟫_ℂ = ⟪w,moment T z V (v : T.H)⟫_ℂ := by
  have a := ordered_product s g d u b r E p z q B D j V c x h t v
  have e : E v = v := by
    rw [proj_unique p]
    exact Subtype.ext (VacuumCorner.self hv)
  rw [e] at a
  rw [← a,(p _).2 w hw]

theorem points : PointClaim := by
  intro T s g d u b r E p z q B D j n V c w v hw hv
  have e (x : Fin n → E4) (h : Fin n → ℕ → Test)
      (k : ∀ i, ShrinksTo (atZero (x i)) (h i)) (m : ℕ) :
      ⟪w,(ordered T D V x (fun i => h i m) v : T.H)⟫_ℂ = ⟪w,moment T z V (v : T.H)⟫_ℂ :=
    formula s g d u b r p q j c x (fun i => (k i m).2.1) hw hv
  constructor
  · refine ⟨fun _ => ⟪w,moment T z V (v : T.H)⟫_ℂ,continuousOn_const,?_⟩
    intro x _
    choose h k using fun i => exists_shrinks (atZero (x i))
    exact ⟨h,k,tendsto_const_nhds.congr' (Eventually.of_forall fun m => (e x h k m).symm)⟩
  · intro F f
    apply extend_points f.1
    intro x hx
    obtain ⟨h,k,l⟩ := f.2 x hx
    exact tendsto_nhds_unique l (tendsto_const_nhds.congr'
      (Eventually.of_forall fun m => (e x h k m).symm))

#print axioms ChiralValues.formula
#print axioms ChiralValues.points
end ChiralValues
