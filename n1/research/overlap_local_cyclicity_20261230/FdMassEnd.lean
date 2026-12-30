import FdMassPower
import FdMassEntry

/-!
# The exact derivative count and energy loss of Operators (5)
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A S : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {j N m : ℕ} {C : ℝ}

theorem precise_order : PreciseClaim := by
  intro T I E J A F s c a b h V j N m C p d
  have q := (plane_trace c a b).mp (trace_zero J)
  obtain ⟨S,⟨e,u,_,t,_,_⟩,-⟩ := real_time_smear A q b
  have r : Represents T S F := fun X f v w => (e X f v w).2.trans (h.1 X f v w).2.symm
  exact mass_vector s t p (order_mass c a b d e) u r

theorem energy_mono (s : T.U.SpectrumIn forwardCone) (v : T.U.smooth)
    {k l : ℕ} (d : k ≤ l) : ‖(T.U.energy k v : T.H)‖ ≤ ‖(T.U.energy l v : T.H)‖ := by
  induction d with
  | refl => exact le_rfl
  | @step l _ ih => exact ih.trans (gain s l v)

theorem common_grid_order (s : T.U.SpectrumIn forwardCone) (p : 0 ≤ C)
    (d : GridOrder E J V j N m C) : GridOrder E J V j (max N m) (max N m) C := by
  intro g x y
  have z := mul_nonneg p (mass_nonneg j g)
  exact (d g x y).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (energy_mono s _ (le_max_left _ _)) z)
    (energy_mono s _ (le_max_right _ _)) (norm_nonneg _) (mul_nonneg z (norm_nonneg _)))

theorem exact_mass : MassClaim := by
  intro T I E J s c p h k
  obtain ⟨A,⟨a,b,⟨F,q,_⟩⟩,_⟩ := spatial_field E J s c p h k
  refine ⟨A,⟨a,b,F,⟨q,?_⟩,fun _ i => plane_field_unique i.1 q⟩,
    fun _ i => WordEstimate.unique c i.1 a i.2.1 b⟩
  intro V
  obtain ⟨j,N,m,C,d,u⟩ := p V
  have y : GridOrder E J V j N m C := u
  refine ⟨j,max N m,C,d,fun r f v => ?_⟩
  rw [two_mul]
  exact precise_order E J A F s c a b q V _ _ _ _ d (common_grid_order s d y) r f v

#print axioms FieldReconstruction.precise_order
#print axioms FieldReconstruction.energy_mono
#print axioms FieldReconstruction.common_grid_order
#print axioms FieldReconstruction.exact_mass
end FieldReconstruction
