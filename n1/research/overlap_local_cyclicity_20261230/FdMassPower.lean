import FdMassTransfer
import EbLimit
import FdBuildBound

/-!
# Recover the vector estimate by testing against the full range of an energy power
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

theorem mass_power (s : T.U.SpectrumIn forwardCone) (e : WeakTime T S)
    (p : 0 ≤ C) (b : InputMass S V j N m C) (a : SharpBound S)
    (k : ℕ) (f : Test) (v w : T.U.smooth) :
    ‖S V f v (T.U.energy k w)‖ ≤
      2^(k+m) * C * operatorMass j (k+m) f * ‖(T.U.energy (k+(N+m)) v : T.H)‖ *
        ‖(w : T.H)‖ := by
  obtain ⟨_,_,h⟩ := a V
  obtain ⟨z,r,q⟩ := image_core s m w
  have t := bra_limit h q f k v
  have y := (hilbert q).norm.const_mul (2^(k+m) * C * operatorMass j (k+m) f *
    ‖(T.U.energy (k+(N+m)) v : T.H)‖)
  refine le_of_tendsto_of_tendsto' t.norm y (fun n => ?_)
  obtain ⟨x,hx⟩ := (show (z n : T.H) ∈ InsertionEstimate.image T m from r n)
  have u : T.U.energy m x = z n := Subtype.ext hx
  have d := mass_transfer s e p b (k+m) f v x
  rw [sum_energy T k m x,u,show N+(k+m) = k+(N+m) by omega] at d
  exact d

theorem mass_vector (s : T.U.SpectrumIn forwardCone) (e : WeakTime T S)
    (p : 0 ≤ C) (b : InputMass S V j N m C) (a : SharpBound S) (r : Represents T S F) :
    OperatorOrder T F V j N m C := by
  intro k f v
  have t := mass_power s e p b a k f v (T.U.energy k (F V f v))
  rw [r,graph_symm] at t
  exact diagonal_norm _ (mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) p) (op_pos _ _ _)) (norm_nonneg _)) t

#print axioms FieldReconstruction.mass_power
#print axioms FieldReconstruction.mass_vector
end FieldReconstruction
