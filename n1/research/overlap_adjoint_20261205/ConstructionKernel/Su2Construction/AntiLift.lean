import Su2Construction.TestData

/-! Conjugate-linear substitutions descend to the exterior algebra.
The opposite product implements reversal, including for odd letters. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

open MulOpposite
variable {I : Type}

structure AntiLift (T : Test I →ₛₗ[starRingEnd ℂ] Test I) where
  action : Bra I →ₛₗ[starRingEnd ℂ] Bra I
  one : action 1 = 1
  mul : ∀ p q, action (p * q) = action q * action p
  letter : ∀ f, action (gen f) = gen (T f)

def liftReverse (T : Test I →ₛₗ[starRingEnd ℂ] Test I) : AntiLift T := by
  letI alg := Algebra.compHom (Bra I)ᵐᵒᵖ (starRingEnd ℂ)
  letI : Module ℂ (Bra I)ᵐᵒᵖ := @Algebra.toModule ℂ (Bra I)ᵐᵒᵖ _ _ alg
  let f : Test I →ₗ[ℂ] (Bra I)ᵐᵒᵖ :=
    { toFun := fun u => op (gen (T u))
      map_add' := fun u v => by simp only [gen,map_add,op_add]
      map_smul' := fun z u => by
        change op (gen (T (z • u))) = op ((starRingEnd ℂ) z • gen (T u))
        rw [map_smulₛₗ,gen,map_smul]; rfl }
  have h : ∀ u, f u * f u = 0 := fun u => by
    change op (gen (T u) * gen (T u)) = 0
    rw [gen,ExteriorAlgebra.ι_sq_zero,op_zero]
  let F := ExteriorAlgebra.lift ℂ (M := Test I) (A := (Bra I)ᵐᵒᵖ) ⟨f,h⟩
  exact ⟨{ toFun := fun P => unop (F P)
           map_add' := fun p q => by rw [map_add,unop_add]
           map_smul' := fun z p => by
             rw [Algebra.smul_def,map_mul,F.commutes,unop_mul,Algebra.smul_def]
             exact (Algebra.commutes ((starRingEnd ℂ) z) (unop (F p))).symm },
    by change unop (F 1) = 1; rw [map_one,unop_one],
    fun p q => by change unop (F (p * q)) = _; rw [map_mul,unop_mul]; rfl,
    fun u => by
      change unop (F (ExteriorAlgebra.ι ℂ u)) = gen (T u)
      rw [show F (ExteriorAlgebra.ι ℂ u) = f u from ExteriorAlgebra.lift_ι_apply ℂ f h u]
      rfl⟩

end XuGap.Su2Construction
end
