import XuGap.FourTerms

/-!
# Euler identity on the original lattice law

The common denominator is divided out only after integration.
The kinetic and gauge terms refer to the original exponent and
the original Haar density, including the two-bump correlation.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {r : ActualU1FiniteRegulator} {l : Link r.geometry.n} {a : Fin 3} {k : ℕ}
    {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    {b : r.gaugeConfig → ℂ}

def linkAverage (r : ActualU1FiniteRegulator) (F : r.gaugeConfig → ℂ) : ℂ :=
  (∫ V, F V ∂linkMeasure r.geometry.n) / actualU1VacuumDenominator r

theorem linkAverage_word (r : ActualU1FiniteRegulator)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) :
    linkAverage r (linkReading r (fun _ => 1) B) = actualU1SourceFunctional r ⟨k,B⟩ := by
  have he : linkReading r (fun _ => 1) B = fun V => originalProduct r V (B V) :=
    funext fun V => (linkReading_original _ _ _ V).trans (one_mul _)
  rw [he]
  rfl

theorem linkEuler_integral (h : LinkC1 l a b) (hb : LinkRows r l a B) :
    (∫ V, linkGaugeTerm r l a b B V ∂linkMeasure r.geometry.n) +
      ((∫ V, linkScalarTerm r l a b B V ∂linkMeasure r.geometry.n) +
      ((∫ V, linkSourceTerm r l a b B V ∂linkMeasure r.geometry.n) +
      (∫ V, linkKineticTerm r l a b B V ∂linkMeasure r.geometry.n))) = 0 := by
  obtain ⟨hc,hs,hi,hk⟩ := linkReading_continuous h hb
  have h₁ := link_cont_integrable hc
  have h₂ := link_cont_integrable hs
  have h₃ := link_cont_integrable hi
  have h₄ := link_cont_integrable hk
  have ht := (linkAction_haar_zero l a (linkReading r b B)
    (fun p => (oneLink_regular l a).weighted r.beta ((h.mul hb.word) p))).2
  simp_rw [linkReading_split h hb] at ht
  have h₃₄ : Integrable (fun V => linkSourceTerm r l a b B V + linkKineticTerm r l a b B V)
      (linkMeasure r.geometry.n) := h₃.add h₄
  have h₂₃₄ : Integrable (fun V => linkScalarTerm r l a b B V +
      (linkSourceTerm r l a b B V + linkKineticTerm r l a b B V))
      (linkMeasure r.geometry.n) := h₂.add h₃₄
  rw [integral_add h₁ h₂₃₄,integral_add h₂ h₃₄,integral_add h₃ h₄] at ht
  exact ht

def originalLinkEuler (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    (b : r.gaugeConfig → ℂ) (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) : Prop :=
  0 < (actualU1VacuumDenominator r).re ∧ (actualU1VacuumDenominator r).im = 0 ∧
    Integrable (linkGaugeTerm r l a b B) (linkMeasure r.geometry.n) ∧
    Integrable (linkScalarTerm r l a b B) (linkMeasure r.geometry.n) ∧
    Integrable (linkSourceTerm r l a b B) (linkMeasure r.geometry.n) ∧
    Integrable (linkKineticTerm r l a b B) (linkMeasure r.geometry.n) ∧
    linkAverage r (linkGaugeTerm r l a b B) +
      (linkAverage r (linkScalarTerm r l a b B) +
      (linkAverage r (linkSourceTerm r l a b B) +
      linkAverage r (linkKineticTerm r l a b B))) = 0

theorem originalLinkEuler_of_rows (h : LinkC1 l a b) (hb : LinkRows r l a B) :
    originalLinkEuler r l a b B := by
  obtain ⟨hc,hs,hi,hk⟩ := linkReading_continuous h hb
  obtain ⟨hpos,hreal⟩ := actualU1_partition_pos r
  refine ⟨hpos,hreal,link_cont_integrable hc,link_cont_integrable hs,link_cont_integrable hi,
    link_cont_integrable hk,?_⟩
  simp only [linkAverage,← add_div,linkEuler_integral h hb,zero_div]

theorem originalLinkEuler_fixed (r : ActualU1FiniteRegulator)
    (l : Link r.geometry.n) (a : Fin 3) (C : Matrix (Fin k) r.slots ℂ) :
    originalLinkEuler r l a (fun _ => 1) (fun _ => C) :=
  originalLinkEuler_of_rows (linkC1_const _ _ _) (linkRows_const _ _ _ _)

end XuGap

#print axioms XuGap.linkAverage_word
#print axioms XuGap.linkEuler_integral
#print axioms XuGap.originalLinkEuler_of_rows
#print axioms XuGap.originalLinkEuler_fixed
