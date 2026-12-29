import D4Bridge.SpinPass

/-! Trace-two spin matrices admit affine interpolation through the identity. Two conjugate parameter values on the real axis separate at i. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action)

def spinBlend (M : Module.End ℂ WeylPair) (z : ℂ) : Module.End ℂ WeylPair :=
  1 + z • (M - 1)

theorem blend_unit {M : Module.End ℂ WeylPair} (det : unitSpin M)
    (tr : M (spinUnit 0) 0 + M (spinUnit 1) 1 = 2) (z : ℂ) :
    unitSpin (spinBlend M z) := by
  unfold unitSpin at det ⊢
  simp only [spinBlend,LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    show spinUnit 0 0 = 1 by simp [spinUnit],
    show spinUnit 1 1 = 1 by simp [spinUnit],
    show spinUnit 0 1 = 0 by simp [spinUnit,Pi.single_apply],
    show spinUnit 1 0 = 0 by simp [spinUnit,Pi.single_apply]]
  linear_combination z^2 * det + (z - z^2) * tr

theorem blend_entire (M : Module.End ℂ WeylPair) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : spinEntire (fun z => spinBlend M (f z)) := by
  intro u i
  simp only [spinBlend,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  exact (hf.mul_const _).const_add _

theorem shear_pass {M : Module.End ℂ WeylPair} (det : unitSpin M)
    (tr : M (spinUnit 0) 0 + M (spinUnit 1) 1 = 2) :
    rightPass B M := by
  let a (z : ℂ) := (1 + Complex.I * z)/2
  let b (z : ℂ) := (1 - Complex.I * z)/2
  choose g eq using fun t : ℝ => B.full _ (blend_unit det tr (a t))
  have da : Differentiable ℂ a := by unfold a; fun_prop
  have db : Differentiable ℂ b := by unfold b; fun_prop
  refine ⟨fun z => spinBlend M (a z),fun z => spinBlend (dottedMap M) (b z),g,
    blend_entire M da,blend_entire _ db,fun t => (eq t).symm,?_,?_,?_⟩
  · intro t
    rw [eq]
    have e : b t = conj (a t) := by simp [b,a,sub_eq_add_neg,map_ofNat]
    ext u j
    simp [e,dottedMap,spinBlend]
  · simp [a,spinBlend]
  · have e : b Complex.I = 1 := by simp [b]
    simp [e,spinBlend]

#print axioms XuGap.NativeSchwartz.spinBlend
#print axioms XuGap.NativeSchwartz.blend_unit
#print axioms XuGap.NativeSchwartz.blend_entire
#print axioms XuGap.NativeSchwartz.shear_pass
end XuGap.NativeSchwartz
