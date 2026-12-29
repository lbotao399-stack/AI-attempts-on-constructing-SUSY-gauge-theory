import PhysicalSelection.FluxPoint
import CommonRing.ThinAction

/-! The fixed primary q acts on the conjugate bilinear. In the physical
frame the two dotted components are epsilon times primary q. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3000000
variable {H U W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    (K : OriginalU11RawFlux851 (V := U) J)
    (M : Bool → W → OriginalU06HeatFamily851 J)
    (q : Fin 2 → Module.End ℂ W) (c : ℂ)
    (scale : ∀ p w (z : ℂ) n, (M p (z • w)).matrix (originalWordHeatTime851 n) =
      z • (M p w).matrix (originalWordHeatTime851 n))
    (ward : ∀ i p w, originalU11PointHeatMatrix851 K (M p w) (M (!p) (c • q i w)) p
      (K.q i) (K.bar i))
local notation "D" => J.resolution.smooth
local notation "G" => K.physicalLower J

include scale in
omit [CompleteSpace H] in
theorem flux_word_scale (p : Bool) (w : W) (z : ℂ) (u v : D) :
    originalU06Read851 (M p (z • w)) 0 u v = z * originalU06Read851 (M p w) 0 u v := by
  refine tendsto_nhds_unique_of_eventuallyEq (flux_limit (M p (z • w)) u v)
    ((flux_limit (M p w) u v).const_mul z) (Eventually.of_forall fun n => ?_)
  simp only [scale,ContinuousLinearMap.smul_apply,inner_smul_right]

include scale in
omit [CompleteSpace H] in
theorem flux_zero (p : Bool) (u v : D) : originalU06Read851 (M p 0) 0 u v = 0 := by
  simpa using flux_word_scale M scale p 0 0 u v

include ward scale in
theorem flux_lower (i : Fin 2) (p : Bool) (w : W) (u v : D) :
    (if p then originalU06Read851 (M p w) 0 ((G).Q i u) v +
      originalU06Read851 (M p w) 0 u ((G).bar i v)
    else originalU06Read851 (M p w) 0 ((G).Q i u) v -
      originalU06Read851 (M p w) 0 u ((G).bar i v)) =
        originalU06Read851 (M (!p) (originalFZLowerBar851 q c i w)) 0 u v := by
  fin_cases i
  · exact flux_point K _ _ 1 p (ward 1 p w) u v
  · have e := flux_point K _ _ 0 p (ward 0 p w) u v
    change (if p then originalU06Read851 (M p w) 0 (-(originalRawBar851 J K 0 u)) v +
      originalU06Read851 (M p w) 0 u (-(originalRawQ851 J K 0 v))
      else originalU06Read851 (M p w) 0 (-(originalRawBar851 J K 0 u)) v -
      originalU06Read851 (M p w) 0 u (-(originalRawQ851 J K 0 v))) =
        originalU06Read851 (M (!p) ((-c) • q 0 w)) 0 u v
    rw [flux_word_scale M scale] at e
    rw [flux_word_scale M scale,neg_mul,← e]
    cases p <;> simp only [if_true,if_false,Bool.false_eq_true,map_neg,LinearMap.neg_apply] <;> abel

variable {V : Type} [AddCommGroup V] [Module ℂ V] {A : CurlLine V} {F : ThinCurrent A}
    {Q : Fin 2 → Module.End ℂ W} (L : ThinAction F Q (originalFZLowerBar851 q c))

include ward scale in
theorem flux_chiral (i : Fin 2) (u v : D) :
    (originalU06PointForm851 (M false (L.send F.φ))).read 0 ((G).Q i u) v =
      (originalU06PointForm851 (M false (L.send F.φ))).read 0 u ((G).bar i v) := by
  have e := flux_lower K M q c scale ward i false (L.send F.φ) u v
  rw [L.chiral,flux_zero M scale] at e
  exact sub_eq_zero.mp e

#print axioms XuGap.NativeSchwartz.flux_word_scale
#print axioms XuGap.NativeSchwartz.flux_zero
#print axioms XuGap.NativeSchwartz.flux_lower
#print axioms XuGap.NativeSchwartz.flux_chiral
end XuGap.NativeSchwartz
