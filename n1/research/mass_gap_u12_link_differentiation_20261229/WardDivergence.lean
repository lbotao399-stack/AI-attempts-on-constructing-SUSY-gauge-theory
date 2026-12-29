import XuGap.WardLinkAction

/-!
# The original measured change of variables, with the density derivative
-/

noncomputable section
open MeasureTheory
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.External

theorem regroup {E : Type} [AddCommGroup E] [Module ℂ E]
    (W F : E →ₗ[ℂ] ℂ) (d r : ℂ) (L : E →ₗ[ℂ] E) (a y z : E)
    (h : W (y + L a) = W z) :
    W (r • y) + (d • F + W.comp L) (r • a) = r * (d * F a + W z) := by
  rw [← h]
  simp only [map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    map_add,smul_eq_mul]
  ring

variable {n : ℕ} [NeZero n] {I : Type} (s : External n I) (R : LinkRotation n)
    (β m : ℝ) (l : List I) (x dx : Config n → Bra (Slot n))

def change (U : Config n) : Bra (Slot n) :=
  s.rows U l (dx U + centeredSpin R m U (x U)) + s.inserted R m U l (x U)

def divergence (U : Config n) : ℂ :=
  reversal ℂ l.length *
    (velocity R.flow (gaugeFactor β) U * centeredSea m U (s.rows U l (x U)) +
      centeredValue β m U (s.change R m l x dx U))

theorem change_read (U : Config n) :
    centeredValue β m U
      (s.tangent R U l (x U) (dx U) + centeredSpin R m U (s.rows U l (x U))) =
      centeredValue β m U (s.change R m l x dx U) := by
  by_cases ha : gaugeDensity β U = 0
  · simp only [(centered_dead R β m U ha).1,LinearMap.zero_apply]
  · rw [s.spin_word R m U ha]
    rfl

theorem divergence_eq :
    s.divergence R β m l x dx =
      carriedResponse R β m (s.value l x) (s.variationWord R l x dx) := by
  funext U
  rw [carriedResponse,value_packet,variationWord,divergence,centeredResponse]
  exact (regroup _ _ _ _ _ _ _ _ (s.change_read R β m l x dx U)).symm

variable {R x dx}

theorem divergence_continuous (hs : s.Smooth R) (hx : Carried R x dx) :
    Continuous (s.divergence R β m l x dx) := by
  rw [divergence_eq]
  exact (s.carried hs hx l).continuous β m

theorem divergence_integrable (hs : s.Smooth R) (hx : Carried R x dx) :
    Integrable (s.divergence R β m l x dx) (linkMeasure n) := by
  letI := links_probability n
  exact (s.divergence_continuous β m l hs hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem link_ward (hs : s.Smooth R) (hx : Carried R x dx) :
    (∫ U, s.divergence R β m l x dx U ∂linkMeasure n) = 0 := by
  rw [divergence_eq]
  exact (s.carried hs hx l).ward β m

#print axioms XuGap.Measured.External.regroup
#print axioms XuGap.Measured.External.change
#print axioms XuGap.Measured.External.divergence
#print axioms XuGap.Measured.External.change_read
#print axioms XuGap.Measured.External.divergence_eq
#print axioms XuGap.Measured.External.divergence_continuous
#print axioms XuGap.Measured.External.divergence_integrable
#print axioms XuGap.Measured.External.link_ward

end XuGap.Measured.External
