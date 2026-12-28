import XuGap.SeamSummation

/-!
# The raw supercurrent and the defect

Keep the actual integrated defect. Its nonvanishing terms are allowed
at finite spacing. This is before current mixing or restoration.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01
variable (r : ActualU1FiniteRegulator) (ξ : Site r.geometry.n → Fin 4 → ℂ) (g : ℝ)
    {k : ℕ} (b : r.gaugeConfig → ℂ) (u : r.gaugeConfig → r.slots → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)

def microscopicBreaking (V : r.gaugeConfig) : ℂ :=
  -(susyShiftExponent r ξ b u B V +
    ∑ l, ∑ a, transportExponent r ξ g b u B l a V) - currentDivergence r ξ b u B V

theorem microscopic_split (V : r.gaugeConfig) :
    wardAction r ξ g b u B V =
      currentSmeared r ξ b u B V + microscopicBreaking r ξ g b u B V := by
  rw [microscopicBreaking,currentByParts,wardAction]
  ring

variable {r b u B}

theorem WardRegular.current_cont (h : WardRegular r b u B) :
    Continuous (currentSmeared r ξ b u B) := by
  have hc := h (0,0) 0
  have hr (μ s : Fin 4) (x : Site r.geometry.n) :
      LinkRow r (0,0) 0 (fun V => supercurrentRow V x μ s) :=
    linkRow_clover r (0,0) 0 (.current x μ s)
  have hs (μ s : Fin 4) (x : Site r.geometry.n) :
      Continuous (fun V => orderedCurrent r b u B V μ s x) := by
    have hR := hc.2.2.append (hr μ s x) hc.2.1
    have hw := (linkWeight_continuous_mul (0,0) 0 r.beta
      (fun _ hv => linkValue_continuous (hc.1.mul hR.word) hv)).1
    exact hw.congr (fun V => linkReading_original _ _ _ V)
  unfold currentSmeared
  exact (continuous_finset_sum _ fun μ _ => continuous_finset_sum _ fun s _ =>
    continuous_finset_sum _ fun x _ => (hs μ s x).mul continuous_const).neg

theorem WardRegular.breaking_cont (h : WardRegular r b u B) :
    Continuous (microscopicBreaking r ξ g b u B) := by
  have hd := h.current_cont ξ
  have ha := (ward_functions_continuous ξ g h).2
  exact (ha.sub hd).congr fun V => by rw [← currentByParts]; rfl

def currentWardStatement (r : ActualU1FiniteRegulator)
    (ξ : Site r.geometry.n → Fin 4 → ℂ) (g : ℝ) {k : ℕ} (b : r.gaugeConfig → ℂ)
    (u : r.gaugeConfig → r.slots → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) : Prop :=
  undividedWard r ξ g b u B ∧
    Integrable (currentSmeared r ξ b u B) (linkMeasure r.geometry.n) ∧
    Integrable (microscopicBreaking r ξ g b u B) (linkMeasure r.geometry.n) ∧
    linkAverage r (currentSmeared r ξ b u B) =
      linkAverage r (wardContact r ξ g b u B) - linkAverage r (microscopicBreaking r ξ g b u B)

theorem original_current_Ward (h : WardRegular r b u B) :
    currentWardStatement r ξ g b u B := by
  have hw := ward_formula ξ g h
  have hc := link_cont_integrable (h.current_cont ξ)
  have hm := link_cont_integrable (h.breaking_cont ξ g)
  refine ⟨hw,hc,hm,?_⟩
  rw [hw.2.2.2.2]
  unfold linkAverage
  simp_rw [microscopic_split]
  rw [integral_add hc hm,add_div,add_sub_cancel_right]

end XuGap

#print axioms XuGap.microscopic_split
#print axioms XuGap.WardRegular.current_cont
#print axioms XuGap.WardRegular.breaking_cont
#print axioms XuGap.original_current_Ward
