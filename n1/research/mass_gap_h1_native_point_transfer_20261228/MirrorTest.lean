import D4Bridge.RawBlocks

/-!
# The conjugate test and the opposite array

The two energy cuts are interchanged by the Hilbert adjoint. The
conjugation applies to the test in position space, with no reflection.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)


open scoped ComplexConjugate

def conjugated (f : SpaceTest) : SpaceTest :=
  SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℂ).comp
    Complex.conjCLE.toContinuousLinearMap)
      (Function.HasTemperateGrowth.const (E := Momentum) (1 : ℂ)) f

theorem conjugated_apply (f : SpaceTest) (x : Momentum) : conjugated f x = conj (f x) := by
  change conj (f x) * (1 : ℂ) = _
  exact mul_one _

def opposite (l m i : ℕ) := star (D m l i)

private theorem star_cut (b : ℝ) : star (S.cut b) = S.cut b := by
  ext x
  apply ext_inner_left ℂ
  intro y
  change ⟪y,ContinuousLinearMap.adjoint (S.cut b) x⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,(S.cut_band b).hermitian]

include hD in
theorem raw_opposite : Raw S e (opposite D) C p := by
  refine ⟨fun {l n} h m i => ?_,fun l {m k} h i => ?_,fun l m i => ?_⟩
  · simpa only [opposite,star_mul,star_cut] using congrArg star (hD.2.1 m h i)
  · simpa only [opposite,star_mul,star_cut] using congrArg star (hD.1 h l i)
  · change ‖ContinuousLinearMap.adjoint (D m l i)‖ ≤ _
    rw [ContinuousLinearMap.adjoint.norm_map, add_right_comm (1:ℝ)]
    exact hD.2.2 m l i

private theorem star_wave (b r : ℝ) (x : Momentum) : star (wave S b r x) = wave S b (-r) x := by
  have hu : star (S.move (r • x)) = S.move (-(r • x)) := by
    ext v
    apply ext_inner_left ℂ
    intro u
    change ⟪u,ContinuousLinearMap.adjoint (S.move (r • x)) v⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,S.move_inner]
  unfold JointSpectrum.move at hu
  rw [wave,star_mul,hu,star_cut,wave,neg_smul,← (S.U_cut _ _).eq]

private def realStar : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) where
  toFun := star
  map_add' := star_add
  map_smul' := by intro c A; rw [star_smul,star_trivial,RingHom.id_apply]
  cont := continuous_star

include he in
theorem sample_adjoint (f : SpaceTest) (l m i : ℕ) :
    star (sample S e D f l m i) = sample S e (opposite D) (conjugated f) m l i := by
  change realStar (sample S e D f l m i) = _
  unfold sample
  rw [← ContinuousLinearMap.integral_comp_comm _ (op_integrable S e D he f l m i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change star (f x • _) = (conjugated f) x • (_ * opposite D m l i * _)
  rw [star_smul,star_mul,star_mul,star_wave,star_wave,neg_neg,conjugated_apply,opposite,
    mul_assoc]
  rfl

#print axioms XuGap.NativeSchwartz.conjugated
#print axioms XuGap.NativeSchwartz.conjugated_apply
#print axioms XuGap.NativeSchwartz.opposite
#print axioms XuGap.NativeSchwartz.raw_opposite
#print axioms XuGap.NativeSchwartz.sample_adjoint
end XuGap.NativeSchwartz
