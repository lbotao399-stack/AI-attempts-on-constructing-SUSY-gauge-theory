import XuGap.HookPhases
import XuGap.CurrentScalar

/-!
# The phase of a single charge on a bosonic field

Conjugation of the even commutator reverses its order. The minus
sign combines with the conjugate of the common descent phase. The
same nonzero factor occurs on both sides of the reference curl.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] {F : PointMultiplet G V τ}
    {X Y Z W : Module.End ℂ D}

def adjointPhase : ℂ := -conj descentPhase / descentPhase

theorem adjointPhase_ne : adjointPhase ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
    (Complex.exp_ne_zero _))) (Complex.exp_ne_zero _)

theorem CoreAdjoint.phased_even (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (rotatedAction X false Z) (adjointPhase • rotatedAction Y false W) := by
  have a := (h.even k).factor descentPhase
  have c : adjointPhase * descentPhase = -conj descentPhase :=
    div_mul_cancel₀ _ (Complex.exp_ne_zero _)
  rw [rotatedAction,rotatedAction,LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,c,neg_smul]
  rw [smul_neg] at a
  exact a

variable {L : V →ₛₗ[starRingEnd ℂ] V} (h : FieldDagger F L)

include h

theorem FieldDagger.even_bar {v : V} (hv : ∀ f, F.smear f true v = 0) (i : Fin 2) :
    L (F.bar i v) = adjointPhase • F.Q i (L v) := by
  apply F.detects
  intro f p
  apply (h.adj f p _).unique
  cases p <;> simp only [map_smul,F.hQ,F.hbar,Bool.not_true,Bool.not_false]
  · have m : F.smear f true (L v) = 0 := by
      apply (h.adj f true v).unique
      rw [hv]
      intro x y
      simp
    rw [hv,m,map_zero,map_zero,smul_zero]
    intro x y
    simp
  exact (CoreAdjoint.phased_even (G.adj_bar i) (h.adj f false v))

theorem FieldDagger.current_bar (i j k : Fin 2) :
    L (F.bar k (F.J i j)) = adjointPhase • F.Q k (F.J j i) := by
  rw [h.even_bar (fun f => by simp only [F.hJ,if_true]) k,h.current]

theorem FieldDagger.scalar_star :
    L F.chiralScalar = F.conjugateScalar := by
  have a : L F.X = F.Xstar := by
    apply F.detects
    intro f p
    apply (h.adj f p _).unique
    cases p <;> simp only [F.hX,F.hStar,Bool.false_eq_true,if_false,if_true]
    · exact (F.fz f).adjoint.scalar_add _ _
    intro x y
    simp
  rw [PointMultiplet.chiralScalar,PointMultiplet.conjugateScalar,map_smulₛₗ,map_inv₀,a]

#print axioms XuGap.adjointPhase_ne
#print axioms XuGap.CoreAdjoint.phased_even
#print axioms XuGap.FieldDagger.even_bar
#print axioms XuGap.FieldDagger.current_bar
#print axioms XuGap.FieldDagger.scalar_star
end XuGap
