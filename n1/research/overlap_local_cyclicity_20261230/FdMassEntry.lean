import FdMassSlice
import FdMassTransfer
import FdTraceEnd

/-!
# Pass the exact spatial estimate through the word approximation and the real-time integral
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

theorem energy_convergence {u : ℕ → T.U.smooth} {v : T.U.smooth} (d : Converges T u v)
    (n : ℕ) : Tendsto (fun r => (T.U.energy n (u r) : T.H)) atTop (𝓝 (T.U.energy n v : T.H)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [map_sub,Submodule.coe_sub,norm_sub_rev (T.U.energy n v : T.H)] using d n

theorem order_point (c : Core T (Submodule.span ℂ (Set.range E)))
    (a : Matches E (traceKernel J) A) (b : SharpBound A)
    (d : GridOrder E J V j N m C) (f : Test) (v w : T.U.smooth) (t : ℝ) :
    ‖realSlice A V f v w t‖ ≤ C * gridMass j (spatialSlice t f) *
      ‖(T.U.energy N v : T.H)‖ * ‖(T.U.energy m w : T.H)‖ := by
  obtain ⟨x,y,q,u,k⟩ := spatial_read E J A c a b t v w
  have z := ((energy_convergence q N).norm.const_mul
    (C * gridMass j (spatialSlice t f))).mul (energy_convergence u m).norm
  rw [moved_norm,moved_norm] at z
  exact le_of_tendsto_of_tendsto' (k V f).norm z (fun n => d _ (x n) (y n))

theorem order_mass (c : Core T (Submodule.span ℂ (Set.range E)))
    (a : Matches E (traceKernel J) A) (b : SharpBound A)
    (d : GridOrder E J V j N m C) (e : Smears A S) : InputMass S V j N m C := by
  intro f v w
  obtain ⟨_,_,-,k⟩ := integrated_slice j
  have z := ((((k f).2.1.const_mul C).mul_const
    ‖(T.U.energy N v : T.H)‖).mul_const ‖(T.U.energy m w : T.H)‖)
  rw [(e V f v w).2]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (e V f v w).1.norm z (order_point c a b d f v w)).trans_eq ?_)
  rw [integral_mul_const,integral_mul_const,integral_const_mul,sliceMass]

#print axioms FieldReconstruction.energy_convergence
#print axioms FieldReconstruction.order_point
#print axioms FieldReconstruction.order_mass
end FieldReconstruction
