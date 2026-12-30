import FdPlaneClaim
import FdSharpOrbit
import FdStar

/-!
# Detect profile equalities by compact Schwartz tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {K : Kernel T I} {A : MatrixForm T}

theorem plane_cont (b : SharpBound A) (V : T.L) (v w : T.U.smooth) :
    Continuous (profile A V v w) := by
  obtain ⟨N,m,d⟩ := b V
  obtain ⟨C,P,h⟩ := profile_est d v w
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have q := ((continuous_sup P).tendsto 0).const_mul C
  rw [map_zero,mul_zero] at q
  exact squeeze_zero (fun _ => norm_nonneg _) h q

theorem plane_detect (L R : Test →ₗ[ℂ] ℂ) (l : Continuous L) (r : Continuous R)
    (q : ∀ f : Test, HasCompactSupport f → L f = R f) (f : Test) : L f = R f := by
  exact sub_eq_zero.mp (detect (L-R) (l.sub r) (fun g k => sub_eq_zero.mpr (q g k)) f)

def reverseProfile (L : Test →ₗ[ℂ] ℂ) : Test →ₗ[ℂ] ℂ where
  toFun f := conj (L (Deriv.cj f))
  map_add' := by intro x y; rw [conjugate_add,map_add,map_add]
  map_smul' := by
    intro a x
    simp only [conjugate_scale,map_smul,smul_eq_mul,RingHom.id_apply,map_mul,starRingEnd_self_apply]

theorem reverse_cont {L : Test →ₗ[ℂ] ℂ} (h : Continuous L) : Continuous (reverseProfile L) := by
  have c : Continuous Deriv.cj :=
    (SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous
  exact Complex.continuous_conj.comp (h.comp c)

#print axioms FieldReconstruction.plane_cont
#print axioms FieldReconstruction.plane_detect
#print axioms FieldReconstruction.reverseProfile
#print axioms FieldReconstruction.reverse_cont
end FieldReconstruction
