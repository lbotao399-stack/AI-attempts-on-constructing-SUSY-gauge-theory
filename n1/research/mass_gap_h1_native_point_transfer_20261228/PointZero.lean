import D4Bridge.ColumnMatch
import XuGap.ActualOriginalPointZero
import XuGap.ActualNativeWitnessChoice
import XuGap.ActualNativePointWitness

/-!
# Original projected point estimate

The output of a general test is a bounded column on the true input band.
Only a local approximant is used as a graph on the smooth core.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (B : SpaceTest → NativeCutBlocks S e)
    (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
variable (hp : ∀ i, 0 < e i) (U : Ultrafilter ℕ)

variable (G : Superalgebra (actualJointSpectrum U S e he hp).resolution.smooth)
    (grade : Grading (actualJointSpectrum U S e he hp).resolution.smooth)
    (w : WardCore G grade)
    (p : EnergyCut (G.P 0) (actualJointSpectrum U S e he hp).cut) {K : ℝ} (hk : 0 ≤ K)
    (f : ShortSeed (1/16)) (h : Momentum → ℝ)
    (hp' : ∀ x, 0 ≤ h x) (hc : Continuous h) (hi : Integrable h)
    (h0 : 0 < h 0) (hm : (∫ x,h x)=1)

/-- Only tests supported in the original open diamond require a local
pair. The comparison is before taking an ultralimit and only at input 2. -/
def LocalSource (K : ℝ) : Prop :=
  ∀ a : SpaceTest, ∀ η : ℝ, 0 < η → η ≤ 1 → LocalTest η a →
    ∃ L : OriginalLocalPair S e he,
      (∀ l i v, originalNativeFieldBlock S e L.F l 2 i v = (B a).data l 2 i v) ∧
      L.sourceAverage U S e he h η ∧
      ∀ t : ℝ, 0 < t → ∃ A : LocalReading G grade η K,
        A.op = (actualJointSpectrum U S e he hp).average η ((L.graph U S e he hp).effect t) f.f ∧
        ∃ (he0 : 0 < (1:ℝ)) (hr : 0 < η),
          Nonempty (MeasurementOrbit grade p he0 hr 24 K
            ((actualJointSpectrum U S e he hp).moving A.op 1 η))

variable (ht : Tested S e B D) (hl : LocalSource S e he B hp U G grade p f h K)
include ht hl w hk hp' hc hi h0 hm

theorem low_zero (g : SpaceTest) :
    (actualJointSpectrum U S e he hp).cut 1 *
      (nativeActualLimitBlocks U S e he (B g)).out 2 *
      (actualJointSpectrum U S e he hp).cut 1 = 0 := by
  let T := actualJointSpectrum U S e he hp
  let X := (nativeActualLimitBlocks U S e he (B g)).out 2
  ext1 y
  let x : T.resolution.smooth := ⟨T.cut 1 y,T.cut_smooth 1 y⟩
  have hx : T.cut 1 x = (x:Hilbert U S e he) := by
    change T.cut 1 (T.cut 1 y) = T.cut 1 y
    rw [← ContinuousLinearMap.mul_apply,T.nested le_rfl]
  change T.cut 1 (X x) = 0
  apply actualOriginalPoint_zero T G grade w p hk f h hp' hc hi h0 x
    (T.cut 1 (X x)) ‖X x‖ (norm_nonneg _)
  intro η ε hη hη' hε
  obtain ⟨a,ha,herr⟩ := physical_density S e he B D hp U ht x η ε hη hε g
  obtain ⟨L,hlow,hSource,hLocal⟩ := hl a η hη hη' ha
  rw [local_column S e he hp U (B a) L hlow x hx] at herr
  refine ⟨L.act U S e he hp,L.back U S e he hp,L.adjoint U S e he hp,?_,?_,?_⟩
  · rw [← map_sub]
    apply ((T.cut 1).le_of_opNorm_le (T.cut_band 1).contraction _).trans
    rw [one_mul]
    exact herr.le
  · change ‖(L.act U S e he hp x : Hilbert U S e he)‖ ≤ ‖X x‖ + ε
    let v := (L.act U S e he hp x : Hilbert U S e he)
    have he' : ‖v-X x‖ ≤ ε := by rw [norm_sub_rev]; exact herr.le
    have hnorm := (norm_add_le (X x) (v - X x)).trans (add_le_add le_rfl he')
    rwa [add_sub_cancel] at hnorm
  · intro t hpos
    change (∃ A : LocalReading G grade η K, A.op = T.average η
      ((actualFieldGraph T.resolution.smooth (L.act U S e he hp) (L.back U S e he hp)
        T.resolution.dense (L.adjoint U S e he hp)).effect t) f.f ∧ _) ∧ _
    rw [← L.graph_eq U S e he hp]
    exact ⟨hLocal t hpos,L.broadAverage U S e he hp h hp' hc hi hm η t hpos hSource⟩

theorem original_decay :
    Tendsto (fun i => ‖S.cut (e i) * D 1 1 i * S.cut (e i)‖) (U : Filter ℕ) (𝓝 0) := by
  obtain ⟨g,hg⟩ := plateau_blocks S e B D hp ht
  have hz := low_zero S e he B D hp U G grade w p hk f h hp' hc hi h0 hm ht hl g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hb
  have bad := Ultrafilter.eventually_not.mpr hb
  have hw : ∀ᶠ i in (U : Filter ℕ), ε/2 < ‖(B g).data 1 1 i‖ := by
    filter_upwards [bad] with i hi'
    rw [hg]
    simp only [dist_zero_right,Real.norm_eq_abs,abs_norm,not_lt] at hi'
    exact (half_lt_self hε).trans_le hi'
  obtain ⟨u,v,huv⟩ := actualNativeWitness_of_normLower U S e he (B g) _ (half_pos hε) hw
  exact nativeField_true_low_nonzero U S e he (B g) hp u v _ (by positivity) huv hz

#print axioms XuGap.NativeSchwartz.LocalSource
#print axioms XuGap.NativeSchwartz.low_zero
#print axioms XuGap.NativeSchwartz.original_decay
end XuGap.NativeSchwartz
