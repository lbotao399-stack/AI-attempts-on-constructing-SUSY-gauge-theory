import Regularity.Continuation
import Regularity.SpaceIso

/-!
# Local measurements
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


variable {ε : ℝ} {X : Vec → Fiber}

theorem Weak.open_zero (h : Weak ε X) {Ω : Set Vec} (o : IsOpen Ω) (m : Ω.Nonempty)
    (b : Ω ⊆ unitCell) (a : ∀ᵐ z ∂unitMeasure, z ∈ Ω → X z = 0) :
    X =ᵐ[unitMeasure] 0 := by
  obtain ⟨u,⟨p,q,r⟩,_⟩ := (weak_regular _ _).mp h
  have v : u =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset b r,
      ae_restrict_of_ae_restrict_of_subset b a,ae_restrict_mem o.measurableSet] with x e g k
    exact e.trans (g k)
  have z := Measure.eqOn_open_of_ae_eq v o p.smooth.continuous.continuousOn
    continuous_const.continuousOn
  have t := p.unique_continuation q o m (fun _ hx => z hx)
  exact r.symm.trans (EventuallyEq.of_eq t)

def openCube : Set Vec := Set.univ.pi fun _ => Set.Ioo (0:ℝ) 1

theorem cube_open : IsOpen openCube :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem cube_subset : openCube ⊆ unitCell :=
  fun _ hx i hi => ⟨(hx i hi).1.le,(hx i hi).2⟩

theorem cube_closure : closure openCube = Set.Icc (0:Vec) 1 := by
  rw [openCube,closure_pi_set]
  simp only [closure_Ioo zero_ne_one]
  exact Set.pi_univ_Icc (0:Vec) 1

theorem Weak.detect (h : Weak ε X) {f : Vec → ℝ} (c : Continuous f)
    (m : ∃ z ∈ Set.Icc (0:Vec) 1, 0 < f z)
    (a : ∀ᵐ z ∂unitMeasure, f z * ‖X z‖^2 = 0) : X =ᵐ[unitMeasure] 0 := by
  obtain ⟨z,hz,t⟩ := m
  rw [←cube_closure] at hz
  have o : IsOpen {x | 0 < f x} := isOpen_lt continuous_const c
  apply h.open_zero (o.inter cube_open) (mem_closure_iff.mp hz _ o t)
    (Set.inter_subset_right.trans cube_subset)
  filter_upwards [a] with y g b
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left
    (ne_of_gt (show 0 < f y from b.1))))

#print axioms XuGap.MagneticGrid.Regularity.Weak.open_zero
#print axioms XuGap.MagneticGrid.Regularity.openCube
#print axioms XuGap.MagneticGrid.Regularity.cube_open
#print axioms XuGap.MagneticGrid.Regularity.cube_subset
#print axioms XuGap.MagneticGrid.Regularity.cube_closure
#print axioms XuGap.MagneticGrid.Regularity.Weak.detect

end XuGap.MagneticGrid.Regularity
