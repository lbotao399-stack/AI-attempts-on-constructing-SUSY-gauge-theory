import XuGap.HarmonicTurn

/-!
# Covariance of zeroth and higher moments for an arbitrary test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable [Fintype α]

def AngleModes.project : AngleTest →ₗ[ℂ] ℂ × E where
  toFun := A.shape
  map_add' h k := by
    apply Prod.ext
    · exact integral_add (ρ.integrable h.continuous) (ρ.integrable k.continuous)
    simp only [shape,ContinuousMap.add_apply,add_smul]
    exact integral_add (ρ.integrable (h.continuous.smul A.cont))
      (ρ.integrable (k.continuous.smul A.cont))
  map_smul' c h := by
    apply Prod.ext
    · exact integral_smul c _
    simp only [shape,ContinuousMap.smul_apply,Prod.smul_snd,RingHom.id_apply,
      smul_assoc,integral_smul]

variable {A} {T : Module.End ℂ E} (U : HarmonicTurn A T)

theorem HarmonicTurn.transform (h k : AngleTest)
    (e : ∀ ω, k (sphereTurn U.rot ω) = h ω) :
    modeLift T (A.project h) = A.project k := by
  letI := FiniteDimensional.complete ℂ E
  apply Prod.ext
  · change (∫ ω, h ω ∂ρ.μ) = ∫ ω, k ω ∂ρ.μ
    rw [← ρ.invariant U.rot k]
    simp_rw [e]
  change (LinearMap.toContinuousLinearMap T) (∫ ω, h ω • A.eval ω ∂ρ.μ) = ∫ ω, k ω • A.eval ω ∂ρ.μ
  rw [← ρ.invariant U.rot (fun ω => k ω • A.eval ω),
    ← (LinearMap.toContinuousLinearMap T).integral_comp_comm (ρ.integrable (h.continuous.smul A.cont))]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    change T (h ω • A.eval ω) = k (sphereTurn U.rot ω) • A.eval (sphereTurn U.rot ω)
    rw [map_smul,e,U.move]

theorem HarmonicTurn.reangle (h : AngleTest) :
    modeLift T (A.project h) = A.project (reangle U.rot.symm h) :=
  U.transform _ _ (fun ω => congrArg h (sphereTurn_symm _ ω))

#print axioms XuGap.HarmonicTurn.transform
#print axioms XuGap.HarmonicTurn.reangle

end XuGap
