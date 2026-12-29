import D4Bridge.PairFunctional
import D4Bridge.SpinPivot

/-! A real scaling of a diagonal matrix times a shear tends to each normalized first-row evaluation. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
def spinSqueeze (B : SpinKinematics Z.action) (z : ℂ) (t : ℝ) : Λ :=
  rootDiagonal B (t : ℂ)⁻¹ * upperLift B z

theorem squeeze_formula (B : SpinKinematics Z.action) (z : ℂ) (u : WeylPair)
    {t : ℝ} (ht : 0 < t) :
    (t : ℂ) • B.matrix (spinSqueeze B z t) u =
      (u 0 + z * u 1) • spinUnit 0 + ((t : ℂ)^2 * u 1) • spinUnit 1 := by
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [spinSqueeze,map_mul,Module.End.mul_apply,root_matrix B (inv_ne_zero h),upper_matrix]
  nth_rw 1 [← spinUnit_expansion u]
  simp only [map_add,map_smul,upper_first,upper_second,torus_first,torus_second,inv_inv,
    smul_add,smul_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem squeeze_limit (B : SpinKinematics Z.action) (z : ℂ) (u : WeylPair) :
    Tendsto (fun t : ℝ => (t : ℂ) • B.matrix (spinSqueeze B z t) u)
      (𝓝[>] 0) (𝓝 ((u 0 + z * u 1) • spinUnit 0)) := by
  have he : Continuous fun t : ℝ => (u 0 + z * u 1) • spinUnit 0 +
      ((t : ℂ)^2 * u 1) • spinUnit 1 := by fun_prop
  have h := (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_smul,add_zero] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
    (squeeze_formula B z u ht).symm)

theorem squeeze_dotted (B : SpinKinematics Z.action) (z : ℂ) (d : WeylPair) :
    Tendsto (fun t : ℝ => (t : ℂ) • dottedMap (B.matrix (spinSqueeze B z t)) d)
      (𝓝[>] 0) (𝓝 ((d 0 + conj z * d 1) • spinUnit 0)) := by
  have h := (squeeze_limit B z (conj d)).star
  have h0 : star (spinUnit 0) = spinUnit 0 := spinUnit_real 0
  have hd : star ((conj d) 0 + z * (conj d) 1) = d 0 + conj z * d 1 := by
    change conj (conj (d 0) + z * conj (d 1)) = _
    simp
  have hre : ∀ t : ℝ, star (t : ℂ) = t := fun t => Complex.conj_ofReal t
  simp only [star_smul,hre,hd,h0] at h
  exact h

#print axioms XuGap.NativeSchwartz.spinSqueeze
#print axioms XuGap.NativeSchwartz.squeeze_formula
#print axioms XuGap.NativeSchwartz.squeeze_limit
#print axioms XuGap.NativeSchwartz.squeeze_dotted
end XuGap.NativeSchwartz
