import VaClaim
import VcEnd

/-!
# A bounded compression of every Schwartz-smearing on the invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

variable {V : T.L} {C : ℝ} {s : Finset (ℕ × ℕ)}

theorem compressed_bound (c : 0 ≤ C) (d : Envelope T V C s) (h : Test) (v : T.H) :
    ‖squeeze T (T.field V h) v‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖v‖ := by
  exact (proj_norm _).trans ((d h _ (fixed_proj v)).trans
    (mul_le_mul_of_nonneg_left (proj_norm v) (mul_nonneg c (apply_nonneg _ _))))

theorem continuous_compression (b : OnFixed T) (V : T.L) (h : Test) :
    Continuous (squeeze T (T.field V h)) := by
  obtain ⟨C,s,c,d⟩ := b V
  exact (LinearMap.mkContinuous _ _ (compressed_bound c d h)).continuous

def valueMap (b : OnFixed T) (h : Test) : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H) where
  toFun V := ⟨squeeze T (T.field V h),continuous_compression b V h⟩
  map_add' := by
    intro V W
    ext v
    change (proj T (T.field (V+W) h (proj T v)) : T.H) =
      (proj T (T.field V h (proj T v)) : T.H) + (proj T (T.field W h (proj T v)) : T.H)
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,Submodule.coe_add,plus,Submodule.coe_add]
  map_smul' := by
    intro a V
    ext v
    change (proj T (T.field (a • V) h (proj T v)) : T.H) =
      a • (proj T (T.field V h (proj T v)) : T.H)
    rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,Submodule.coe_smul,scale,
      Submodule.coe_smul]

theorem norm_control : NormClaim := by
  intro T E e z q V C s c d h
  rw [proj_unique e] at q
  rw [← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg c (apply_nonneg _ _))
  intro v
  rw [ContinuousLinearMap.smul_apply,← q]
  exact compressed_bound c d h v

#print axioms SectorValue.compressed_bound
#print axioms SectorValue.continuous_compression
#print axioms SectorValue.valueMap
#print axioms SectorValue.norm_control
end SectorValue
