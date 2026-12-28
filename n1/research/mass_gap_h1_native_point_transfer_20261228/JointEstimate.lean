import D4Bridge.JointLocal

/-! Control the error by both operator norms, then use the two vacuum vectors for the polynomial term. All crop locations share the same threshold. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

omit [CompleteSpace H] in
theorem spatial_input_integrable (S : JointSpectrum H) (A : H →L[ℂ] H)
    {g : Spatial → ℂ} (hg : Integrable g) (v : H) :
    Integrable (fun x => g x • S.transport (spaceVector x) A v) :=
  spatial_smear_integrable hg ((S.transport_cont A v).comp spaceVector.continuous)
    (M:=‖A‖*‖v‖) (fun x => ((S.transport (spaceVector x) A).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (S.transport_bound _ _) (norm_nonneg v)))

theorem input_triangle {E : Type} [NormedAddCommGroup E] {u v : E} {x y K : ℝ}
    (a : ‖u - v‖^2 ≤ 2*x*y) (b : ‖v‖^2 ≤ (K^2+K^2+1)*x*y) :
    ‖u‖^2 ≤ (4*K^2+6)*x*y := by
  have ht : ‖u‖ ≤ ‖u - v‖+‖v‖ := by
    rw [add_comm,norm_sub_rev]
    exact norm_le_norm_add_norm_sub v u
  calc
    _ ≤ (‖u - v‖+‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) ht _
    _ ≤ 2*(‖u-v‖^2+‖v‖^2) := by nlinarith [sq_nonneg (‖u-v‖-‖v‖)]
    _ ≤ 2*(2*x*y+(K^2+K^2+1)*x*y) := by gcongr
    _ = _ := by ring

theorem joint_refined (w : WardLocality X.fields)
    (a : inputPair X (closedBall 0 r) true d A B) (hd : 0 < d)
    {K : ℝ} (ha : ‖A X.fields.vacuum‖ + ‖(X.fields.vacuum:H)‖ ≤ K)
    (hb : ‖B X.fields.vacuum‖ + ‖(X.fields.vacuum:H)‖ ≤ K) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a b c f, b-a ≤ δ → f-c ≤ δ →
      ∀ (g : Spatial → ℂ), Continuous g → Integrable g → Integrable (fun x => ‖g x‖^2) →
      ∀ v : H, ‖∫ y, g y • S.transport (spaceVector y) A
        (S.read (actualTransverseCropSymbol d hd.le a b c f) v)‖^2 ≤
        (4*K^2+6)*‖v‖^2*(volume.real (closedBall (0:Spatial) (6*r)) * ∫ x, ‖g x‖^2) := by
  obtain ⟨G,p,hA,hB⟩ := inputPair_near a zero_lt_one
  have kA := (input_vacuum G hd.le X.ground hA.le).trans ha
  have kB := (input_vacuum G.reverse hd.le X.ground hB.le).trans hb
  obtain ⟨C,_,ref⟩ := poly_refined w p hd
  have ht : Tendsto (fun δ : ℝ => C*√δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul
      ((Real.continuous_sqrt.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)]
    with δ hδ hC
  intro i j k l h₁ h₂ g hc hg hs v
  let u := S.read (actualTransverseCropSymbol d hd.le i j k l) v
  have hnorm : ‖u‖ ≤ ‖v‖ := by
    simpa only [one_mul] using
      (S.read (actualTransverseCropSymbol d hd.le i j k l)).le_of_opNorm_le
        (actualTransverseCrop_contract S d hd.le i j k l) v
  have hy : 0 ≤ volume.real (closedBall (0:Spatial) (6*r)) * ∫ x, ‖g x‖^2 := by positivity
  apply input_triangle (v:=∫ y, g y • S.transport (spaceVector y) (G.inputOp d) u)
  · rw [← integral_sub (spatial_input_integrable S A hg u)
      (spatial_input_integrable S (G.inputOp d) hg u)]
    have t := inputPair_cost (inputPair_sub a p) hA.le hB.le hc hg hs u
    simp only [map_sub,ContinuousLinearMap.sub_apply,smul_sub] at t
    exact t.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num)) hy)
  · simp_rw [← mapped_input]
    refine (ref i j k l hδ h₁ h₂ g hc hg hs v).trans ?_
    apply mul_le_mul_of_nonneg_right _ hy
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) kA 2)
      (pow_le_pow_left₀ (norm_nonneg _) kB 2)) (le_of_lt hC)

#print axioms XuGap.NativeSchwartz.spatial_input_integrable
#print axioms XuGap.NativeSchwartz.input_triangle
#print axioms XuGap.NativeSchwartz.joint_refined
end XuGap.NativeSchwartz
