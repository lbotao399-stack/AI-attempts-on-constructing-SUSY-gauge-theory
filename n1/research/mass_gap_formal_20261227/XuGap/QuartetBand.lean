import XuGap.QuartetReference

/-!
# Gauge-saturated neighbourhood of all passing references

The references need not be countable or admit a choice of frames.
The weight on the band is the original bare face product. In
particular it does not vanish solely because the vacuum has zero modes.
-/

noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {I : Type}

omit [NeZero n] in
theorem gaugeChange_continuous (g : BoxSite n → GaugeSU) : Continuous (gaugeChange g) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

variable (b : PairBoundary)

theorem PairBoundary.dirac_continuous : Continuous (b.dirac (n := n)) := by
  cases b
  · exact physicalOverlap_continuous
  · exact magneticOverlap_continuous

theorem PairBoundary.faces_continuous (β : ℝ) : Continuous (b.faceProduct (n := n) β) := by
  cases b
  · exact gaugeDensity_continuous β
  · exact magneticDensity_continuous β

def PairBoundary.quartetBand (B : I → Finset (BoxSite n)) (C κ p θ : ℝ) : Set (BoxGauge n) :=
  {U | ∃ g D, quartetReference D B C κ p ∧ ‖D-b.dirac (gaugeChange g U)‖ < θ}

def PairBoundary.bandWeight (β : ℝ) (B : I → Finset (BoxSite n)) (C κ p θ : ℝ) : ℝ :=
  ∫ U in b.quartetBand B C κ p θ, b.faceProduct β U ∂boxHaar n

theorem PairBoundary.band_open (B : I → Finset (BoxSite n)) (C κ p θ : ℝ) :
    IsOpen (b.quartetBand B C κ p θ) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro U ⟨g,D,h,hu⟩
  have hc : Continuous (fun V => ‖D-b.dirac (gaugeChange g V)‖) :=
    (continuous_const.sub (b.dirac_continuous.comp (gaugeChange_continuous g))).norm
  exact ⟨_,fun _ hv => ⟨g,D,h,hv⟩,isOpen_lt hc continuous_const,hu⟩

theorem PairBoundary.band_nonneg (β : ℝ) (B : I → Finset (BoxSite n)) (C κ p θ : ℝ) :
    0 ≤ b.bandWeight β B C κ p θ :=
  integral_nonneg (fun U => b.gauge_nonneg β U)

theorem PairBoundary.band_pos {β C κ p θ : ℝ} {B : I → Finset (BoxSite n)}
    {U : BoxGauge n} (hu : 0 < b.faceProduct β U)
    (h : quartetReference (b.dirac U) B C κ p) (ht : 0 < θ) :
    0 < b.bandWeight β B C κ p θ := by
  let S := b.quartetBand B C κ p θ
  have hm : U ∈ S := by
    refine ⟨1,b.dirac U,h,?_⟩
    have hz : gaugeChange 1 U = U := by funext e; simp [gaugeChange]
    rwa [hz,sub_self,norm_zero]
  have ho : IsOpen S := b.band_open _ _ _ _ _
  have hi : Integrable (b.faceProduct (n := n) β) (boxHaar n) :=
    (b.faces_continuous β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (b.gauge_nonneg β)) (hi.integrableOn (s := S))).mpr
  have ha : IsOpen (Function.support (b.faceProduct (n := n) β)) :=
    isOpen_ne_fun (b.faces_continuous β) continuous_const
  exact (ha.inter ho).measure_pos _ ⟨U,hu.ne',hm⟩

end XuGap

#print axioms XuGap.gaugeChange_continuous
#print axioms XuGap.PairBoundary.dirac_continuous
#print axioms XuGap.PairBoundary.faces_continuous
#print axioms XuGap.PairBoundary.band_open
#print axioms XuGap.PairBoundary.band_nonneg
#print axioms XuGap.PairBoundary.band_pos
