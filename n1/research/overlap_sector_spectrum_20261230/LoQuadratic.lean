import LoTwiceClaim
import LoTwoBounds
import LoMinimum

/-!
# The diagonal bounds follow from scalar smoothness alone
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzFirst LorentzRaw
namespace LorentzScalar

theorem twice : TwiceClaim := by
  intro T W K P m f w u h
  have i : Positive P w := by simpa only [m.turn_zero] using u.self_of_nhds
  let k := fun s => (P.kernel (P.mirror w) (P.turn s w)).re
  let l := fun s => (⟪P.val w,T.U.lor (boost s) (P.val w)⟫_ℂ).re
  have a : ContDiffAt ℝ 2 k 0 := h.1
  have b : ContDiffAt ℝ 2 l 0 := h.2
  let R := fun s => k (s+s) - 2*k s + k 0
  let B := fun s => 2*k 0 - 2*l s
  have g : ContDiffAt ℝ 2 k (0+0) := by rwa [zero_add]
  have c : ContDiffAt ℝ 2 R 0 :=
    ((g.comp (f := fun s => s+s) 0 (contDiffAt_id.add contDiffAt_id)).sub
      (contDiffAt_const.mul a)).add contDiffAt_const
  have d : ContDiffAt ℝ 2 B 0 := contDiffAt_const.sub (contDiffAt_const.mul b)
  have r : Tendsto (fun s : ℝ => s+s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id'.add continuous_id').tendsto (0:ℝ)
  have n : ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ R s := by
    filter_upwards [u,r.eventually u] with s j y
    dsimp only [R,k]
    rw [← norm_turn m f i j y]
    positivity
  have z : B 0 = 0 := by
    dsimp only [B,k,l]
    rw [← norm_boost m f i]
    simp [boost_zero]
  have o : ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ B s := by
    apply Eventually.of_forall
    intro s
    dsimp only [B,k,l]
    rw [← norm_boost m f i]
    positivity
  obtain ⟨C,p,e⟩ := LorentzScalar.minimum c (by dsimp only [R];rw [zero_add];ring) n
  obtain ⟨M,q,v⟩ := LorentzScalar.minimum d z o
  refine ⟨C+M,by positivity,?_⟩
  filter_upwards [e,v] with s j y
  refine ⟨j.trans ?_,y.trans ?_⟩
  · exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)) _
  · exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)) _

#print axioms LorentzScalar.twice
end LorentzScalar
