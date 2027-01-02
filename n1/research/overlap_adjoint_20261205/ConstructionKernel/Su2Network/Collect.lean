import Su2Network.Trace

/-! Regroup the absolutely summable expansion by length and ordered word before differentiating. No multiplicity is dropped. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {d : Window} {F : Chart n → ℂ} {b c : ℝ}

def coefficient (E : Expansion d F b c) (w : Words n) : ℂ :=
  ∑' i : E.index ⁻¹' {w}, E.coeff i

theorem collect_eval (E : Expansion d F b c) {u : Chart n} (hu : Inside d.radius u) :
    HasSum (fun w => coefficient E w * monomial (letters w) u) (F u) := by
  apply ((E.eval u hu).tsum_fiberwise E.index).congr_fun
  intro w
  rw [coefficient,← tsum_mul_right]
  exact tsum_congr (fun i => by rw [show E.index i.val = w from i.property])

theorem collect_price (E : Expansion d F b c) (g : Words n → ℝ)
    (hg : ∀ w, 0 ≤ g w) (hp : Summable (fun i => ‖E.coeff i‖ * g (E.index i))) :
    Summable (fun w => ‖coefficient E w‖ * g w) ∧
    (∑' w, ‖coefficient E w‖ * g w) ≤ ∑' i, ‖E.coeff i‖ * g (E.index i) := by
  have hs := hp.hasSum.tsum_fiberwise E.index
  have hh (w : Words n) : ‖coefficient E w‖ * g w ≤
      ∑' i : E.index ⁻¹' {w}, ‖E.coeff i‖ * g (E.index i) := by
    have ht : Summable (fun i : E.index ⁻¹' {w} => ‖E.coeff i.val * (g w:ℂ)‖) := by
      apply (hp.subtype (E.index ⁻¹' {w})).congr
      intro i
      simp only [Function.comp_apply,norm_mul,Complex.norm_of_nonneg (hg w)]
      rw [show E.index i.val = w from i.property]
    rw [coefficient,← Complex.norm_of_nonneg (hg w),← norm_mul,← tsum_mul_right]
    apply (norm_tsum_le_tsum_norm ht).trans_eq
    apply tsum_congr
    intro i
    rw [norm_mul,Complex.norm_of_nonneg (hg w),show E.index i.val = w from i.property]
  have hk := Summable.of_nonneg_of_le (fun w => mul_nonneg (norm_nonneg _) (hg w)) hh hs.summable
  exact ⟨hk,(hk.tsum_le_tsum hh hs.summable).trans_eq hs.tsum_eq⟩

theorem grouped (E : Expansion d F b c) :
    Summable (fun w => ‖coefficient E w‖ * toll d w) ∧
    (∑' w, ‖coefficient E w‖ * toll d w) ≤ b :=
  let h := collect_price E (toll d) (fun _ => (toll_pos _ _).le) E.full
  ⟨h.1,h.2.trans E.volume⟩

theorem grouped_mark (E : Expansion d F b c) (a : Label n) :
    Summable (fun w => ‖coefficient E w‖ * marked d a w) ∧
    (∑' w, ‖coefficient E w‖ * marked d a w) ≤ c :=
  let h := collect_price E (marked d a) (marked_nonneg _ _) (marked_sum E a)
  ⟨h.1,h.2.trans (E.root a)⟩

end XuGap.Su2Construction.Network
end
