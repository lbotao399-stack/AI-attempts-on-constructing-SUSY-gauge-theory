import PriceJet
import PriceFlat
import YM.Extra.WILSON_STARTUP.Face

/-! # The matched smooth correction in the native face coordinates -/
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Function YM YM.WilsonStartup YM.Lattice YM.Wilson YM.RG YM.Next.Fluctuations
open scoped ContDiff Matrix.Norms.Frobenius
attribute [local instance] Gauge.frobInner
noncomputable section

variable {G : Gauge} {n : Side} {f : ℝ → ℝ}

def priceFace (G : Gauge) (f : ℝ → ℝ) (p : WilsonStartup.Cell n) (U : Config G n) :=
  f (G.chord (faceValue U p) ^ 2)

theorem priceFace_jet (p : WilsonStartup.Cell n) (U : Config G n) (l : List (Directions G n)) :
    leftDerivs (priceFace G f p) l U =
      priceJet f (l.map (fun A => A ∘ edges p)) (Quad.mat (U ∘ edges p)) := by
  induction l generalizing U with
  | nil =>
    simp only [leftDerivs,List.map_nil,priceJet,priceArgument_actual,read_edges,priceFace]
  | cons A l ih =>
    simp only [List.map_cons,leftDerivs,priceJet,ih]
    have h (s : ℝ) : Quad.mat (increment U (s • A) ∘ edges p) =
        Quad.spin (s • (A ∘ edges p)) (Quad.mat (U ∘ edges p)) :=
      funext fun _ => G.mat_mul ..
    simp only [h]

theorem priceFace_smooth (hf : ContDiff ℝ ∞ f) (p : WilsonStartup.Cell n) (U : Config G n) :
    ContDiff ℝ ∞ (priceFace G f p ∘ increment U) := by
  have h : ContDiff ℝ ∞ (fun v => ‖G.mat (faceValue (increment U v) p) - 1‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp ((mat_face_inc p U).sub contDiff_const)).of_le le_top
  have he (V : Config G n) : G.chord (faceValue V p)^2 =
      ‖G.mat (faceValue V p)-1‖^2 / G.colorScale^2 := by rw [← div_pow]; rfl
  simp only [comp_def,priceFace,he]
  exact hf.comp (h.div_const _)

theorem priceFace_regular (G : Gauge) (hf : ContDiff ℝ ∞ f)
    (p : WilsonStartup.Cell n) (b : BudgetPoint) :
    b.Regular (touched p) (priceFace G f p) := by
  have h (U : Config G n) := ((priceFace_smooth hf p U).of_le
    (m:=(b.order:ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x:=0)
  refine ⟨fun U V he => ?_,?_,fun k U => ?_,fun U _ => h U,
    fun U _ A l hl => Next.Foundations.left_has A hl (h U)⟩
  · rw [priceFace,priceFace,show faceValue U p = faceValue V p from face_local p U V he]
  · exact (hf.continuous.comp ((G.continuous_chord.comp (continuous_travel ..)).pow 2)).measurable
  · rw [priceFace,priceFace,face_gauge,G.chord_conj]

theorem priceFace_four (G : Gauge) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (p : WilsonStartup.Cell n) :
    FlatAt 4 (priceFace G f p ∘ increment 1) 0 := by
  let u := priceFace G id p ∘ increment 1
  have h0 : u 0 = 0 := by simp [u,priceFace,Work.G07.at_zero_increment,face_one]
  have hm : IsLocalMin u 0 := by
    refine Filter.Eventually.of_forall fun v => ?_
    change u 0 ≤ u v
    rw [h0]
    exact sq_nonneg _
  exact price_flat (priceFace_smooth contDiff_id p _) hf h0 hm.fderiv_eq_zero hf0 hf1

theorem priceFace_hessian (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (p : WilsonStartup.Cell n) (x y : Directions G n) :
    logHessian (priceFace G f p) x y = 0 := by
  unfold logHessian
  exact congrArg (fun u : Tensor.T (Directions G n) ℝ 2 => u ![x,y])
    (priceFace_four G hf hf0 hf1 p 2 (by decide))

end
end Paper.Occupied
