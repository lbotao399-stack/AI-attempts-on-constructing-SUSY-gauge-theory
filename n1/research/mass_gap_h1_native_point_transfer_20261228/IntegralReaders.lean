import XuGap.KernelUniqueness

/-! Every angular input is determined by the constant monomial and the ordinary monomial readings. This includes angular order zero. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d m n : ℕ}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite

def readAll (d : ℕ) : ModeInput d →ₗ[ℂ] (AngleIndex d → ℂ) :=
  LinearMap.pi monomialReader

theorem constant_read (p : ModeInput d) :
    monomialReader (⟨⟨0, Nat.succ_pos d⟩, fun _ => 0⟩ : AngleIndex d) p = p.1 := by
  apply sphereInput_scalar (M := LinearMap.fst ℂ ℂ (AngularHilbert d))
  intro ω
  rw [monomialReader_apply]
  simp [indexedMonomial,angleMonomial_apply,sphereInput]

theorem angular_read (f : AngularHilbert d) (p : ModeInput d) :
    ⟪f,p.2⟫_ℂ = ∑ i, conj (cartesianCoeff d i f) * monomialReader i p := by
  let L := (innerₛₗ ℂ f).comp (LinearMap.snd ℂ ℂ (AngularHilbert d))
  let M := ∑ i, conj (cartesianCoeff d i f) • monomialReader i
  have a (ω : UnitSphere₃) : L (sphereInput d ω) = M (sphereInput d ω) := by
    change ⟪f,(cartesianModes d).eval ω⟫_ℂ = _
    rw [← inner_conj_symm,(cartesianModes d).dual,cartesianCoeff_eq]
    simp only [M,LinearMap.sum_apply,LinearMap.smul_apply,monomialReader_apply,
      map_sum,map_mul,map_prod,Complex.conj_ofReal,smul_eq_mul,indexedMonomial,angleMonomial_apply]
  simpa only [M,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using sphereInput_scalar a p

theorem read_injective (d : ℕ) : Function.Injective (readAll d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have e (i : AngleIndex d) : monomialReader i p = 0 := congrFun hp i
  apply Prod.ext
  · exact (constant_read p).symm.trans (e _)
  · apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [angular_read]
    simp only [e,mul_zero,Finset.sum_const_zero]

#print axioms XuGap.NativeSchwartz.readAll
#print axioms XuGap.NativeSchwartz.constant_read
#print axioms XuGap.NativeSchwartz.angular_read
#print axioms XuGap.NativeSchwartz.read_injective
end XuGap.NativeSchwartz
