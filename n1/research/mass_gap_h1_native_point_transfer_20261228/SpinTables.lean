import D4Bridge.ScalarOrbit

/-! All finite spin tables form a countable family of closed subspaces in the topology of pointwise convergence. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
abbrev SpinTable := Σ n : ℕ, Fin n → List SpinEntry

def orbitTable (B : SpinKinematics Z.action) (w : SpinTable) :
    (Fin w.1 → ℂ) →ₗ[ℂ] (Λ → ℂ) where
  toFun c g := ∑ i, spinMonomial (B.matrix g) (w.2 i) * c i
  map_add' x y := by
    funext g
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' t x := by
    funext g
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem orbit_closed (B : SpinKinematics Z.action) (w : SpinTable) :
    IsClosed (LinearMap.range (orbitTable B w) : Set (Λ → ℂ)) :=
  Submodule.closed_of_finiteDimensional _

def diagonalOrbits (C : MultipletChart Z F) (B : SpinKinematics Z.action) : Prop :=
  ∀ (v : V) (a : J.resolution.smooth), ∃ (n : ℕ) (w : Fin n → List SpinEntry)
    (c : Fin n → ℂ), ∀ g,
    C.point v (Z.action.transform g⁻¹ a) (Z.action.transform g⁻¹ a) =
      ∑ i, spinMonomial (B.matrix g) (w i) * c i

#print axioms XuGap.NativeSchwartz.SpinTable
#print axioms XuGap.NativeSchwartz.orbitTable
#print axioms XuGap.NativeSchwartz.orbit_closed
#print axioms XuGap.NativeSchwartz.diagonalOrbits
end XuGap.NativeSchwartz
