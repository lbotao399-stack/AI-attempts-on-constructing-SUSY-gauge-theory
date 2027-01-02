import PriceJet
import PriceFlat
import PriceTaylor

/-! # Vanishing along arbitrary smooth matrix charts at a flat face -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open Function YM YM.WilsonStartup YM.WilsonStartup.Quad Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius
attribute [local instance] Gauge.frobInner
noncomputable section

variable {G : Gauge} {f : ℝ → ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem priceArgument_minimum (V : E → Quad.Space G) (h0 : readMat (V 0) = 1) :
    (priceArgument ∘ V) 0 = 0 ∧ fderiv ℝ (priceArgument ∘ V) 0 = 0 := by
  have h : (priceArgument ∘ V) 0 = 0 := by
    rw [Function.comp_apply,priceArgument,h0,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
  refine ⟨h,IsLocalMin.fderiv_eq_zero ?_⟩
  have hle (x : E) : (priceArgument ∘ V) 0 ≤ (priceArgument ∘ V) x := by
    rw [h,Function.comp_apply,priceArgument]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact Eventually.of_forall hle

private theorem priceSpin_smooth {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (S : A → B → B) (hs : ContDiff ℝ ∞ (uncurry S)) (V : E → B)
    (hv : ContDiff ℝ ∞ V) (a : A) :
    ContDiff ℝ ∞ (fun p : E × ℝ => S (p.2 • a) (V p.1)) := by
  have hd : ContDiff ℝ ∞ (fun p : E × ℝ => p.2 • a) := contDiff_snd.smul contDiff_const
  have hv' : ContDiff ℝ ∞ (fun p : E × ℝ => V p.1) := hv.comp contDiff_fst
  exact hs.comp (hd.prodMk hv')

theorem priceJet_flat (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hf1 : _root_.deriv f 0 = 0)
    (l : List (Quad.Dir G)) (V : E → Quad.Space G) (hv : ContDiff ℝ ∞ V)
    (h0 : readMat (V 0) = 1) :
    FlatAt (4-l.length) (priceJet f l ∘ V) 0 := by
  induction l generalizing E with
  | nil =>
    obtain ⟨h,hm⟩ := priceArgument_minimum V h0
    simp only [List.length_nil,Nat.sub_zero,priceJet,Function.comp_def]
    exact price_flat (u:=priceArgument ∘ V) (f:=f) ((priceArgument_smooth G).comp hv) hf h hm hf0 hf1
  | cons a l ih =>
    let F := fun p : E × ℝ => spin (p.2 • a) (V p.1)
    have hF : ContDiff ℝ ∞ F := priceSpin_smooth (A:=Quad.Dir G) (B:=Quad.Space G)
      spin (spin_diff.of_le le_top) V hv a
    have he : F 0 = V 0 := by
      funext i
      simp [F,spin]
    have H := ih F hF (by rw [he,h0])
    have hd : ContDiff ℝ ∞ (priceJet f l ∘ F) := by
      have ht := (priceJet_smooth G hf l.length).comp
        ((contDiff_const (c:=fun i : Fin l.length => l.get i)).prodMk hF)
      simpa only [List.ofFn_get,Function.comp_def] using ht
    rw [List.length_cons,← Nat.sub_sub]
    rw [priceJet]
    exact smooth_partial_zero H hd

end
end Paper.Occupied
