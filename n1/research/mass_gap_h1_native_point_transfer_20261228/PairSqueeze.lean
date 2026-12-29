import D4Bridge.SpinSqueeze

/-! The squeeze is tested after a linear functional. No topology or completeness of the field space enters. -/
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
def pairLaw (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V)
    (E : BiSpin m n →ₗ[ℂ] V) : Prop :=
  ∀ g u d, A g (E (spinPairPower m n u d)) =
    E (spinPairPower m n (B.matrix g u) (dottedMap (B.matrix g) d))

def pairFirst (m n : ℕ) : BiSpin m n :=
  spinPairPower m n (spinUnit 0) (spinUnit 0)

theorem pair_homogeneous (m n : ℕ) (a b : ℂ) (u d : WeylPair) :
    spinPairPower m n (a • u) (b • d) = (a^m * b^n) • spinPairPower m n u d := by
  ext ⟨i,j⟩
  simp only [spinPairPower,spinPower,Pi.smul_apply,smul_eq_mul,mul_pow]
  have em : a^m = a^(m-i.val) * a^i.val := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have en : b^n = b^(n-j.val) * b^j.val := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [em,en]
  ring

theorem pair_continuous (m n : ℕ) :
    Continuous (fun p : WeylPair × WeylPair => spinPairPower m n p.1 p.2) := by
  apply continuous_pi
  intro i
  simp only [spinPairPower,spinPower]
  fun_prop

theorem pair_squeeze {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E)
    (p : Module.Dual ℂ V) (z : ℂ) (x : BiSpin m n) :
    Tendsto (fun t : ℝ => (t : ℂ)^(m+n) * p (A (spinSqueeze B z t) (E x)))
      (𝓝[>] 0) (𝓝 (pairFunctional m n z x * p (E (pairFirst m n)))) := by
  have hx : x ∈ Submodule.span ℂ (range fun v : WeylPair × WeylPair =>
      spinPairPower m n v.1 v.2) := by rw [spinPair_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,d⟩,rfl⟩ := hx
    have he := ((p.comp E).continuous_of_finiteDimensional.comp
      (pair_continuous m n)).continuousAt.tendsto.comp
        ((squeeze_limit B z u).prodMk_nhds (squeeze_dotted B z d))
    simp only [Function.comp_def,LinearMap.comp_apply,pair_homogeneous,map_smul,smul_eq_mul] at he
    unfold pairLaw at h
    simp only [h,pair_pure,pairFirst,pow_add]
    exact he
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,mul_add,add_mul]
    exact hx.add hy
  | smul a x _ hx =>
    simp only [map_smul,smul_eq_mul,mul_assoc]
    simpa only [mul_left_comm] using (tendsto_const_nhds (x := a)).mul hx

#print axioms XuGap.NativeSchwartz.pairLaw
#print axioms XuGap.NativeSchwartz.pairFirst
#print axioms XuGap.NativeSchwartz.pair_homogeneous
#print axioms XuGap.NativeSchwartz.pair_continuous
#print axioms XuGap.NativeSchwartz.pair_squeeze
end XuGap.NativeSchwartz
