import OsSpinClaim
import OsForm
import OsQuotient

/-!
# The reflected Euclidean pairing extends to arbitrary finite lists
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
variable {h : List L → ℂ} (k : SpinWords M h)

theorem spin_pair (A : rotations) (u v : Word R →₀ ℂ) :
    form (kernel R h) u (k.rotate A v) =
    form (kernel R h) (k.rotate A⁻¹ u) v := by
  induction u using generate with
  | zero => simp [form]
  | add u v a b => rw [map_add,add_left,add_left,a,b]
  | scale c u a => rw [map_smul,smul_left,smul_left,a]
  | single u =>
    induction v using generate with
    | zero => simp [form]
    | add v w a b => rw [map_add,add_right,add_right,a,b]
    | scale c v a => rw [map_smul,smul_right,smul_right,a]
    | single v => exact k.pair A u v

theorem spin_form (A : rotations) (u v : Word R →₀ ℂ) :
    form (kernel R h) (k.rotate A u) (k.rotate A v) = form (kernel R h) u v := by
  rw [spin_pair k,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,
    Module.End.one_apply]

theorem spin_norm (e : Realizes (kernel R h) S) (A : rotations) (u : Word R →₀ ℂ) :
    letI := S.normed
    ‖S.read (k.rotate A u)‖ = ‖S.read u‖ := by
  letI := S.normed
  letI := S.inner
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),e.1,e.1,spin_form]

#print axioms OsReflection.spin_pair
#print axioms OsReflection.spin_form
#print axioms OsReflection.spin_norm
end OsReflection
