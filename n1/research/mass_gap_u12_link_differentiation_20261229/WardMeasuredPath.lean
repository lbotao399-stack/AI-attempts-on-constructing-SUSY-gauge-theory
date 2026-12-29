import XuGap.WardOriginal
import XuGap.WardLiteralPath
import XuGap.WardPhase

/-!
# Directional derivatives of the normalized readings with a moving scalar

The same physical denominator is held fixed through all terms.
Regularity of rows and scalar coefficients is used on the open
Wilson neighborhood only.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sources

variable {r : XuGap.ActualU1FiniteRegulator} {I : Type}
    (s : Sources r I) (R : LinkRotation r.geometry.n)
    (x : Word r) (c : r.gaugeConfig → ℂ) (l : List I)

def rate : r.gaugeConfig → ℂ := velocity R.flow (s.reading x c l)

theorem scalar_word : s.reading x c l = s.reading (fun U => c U • x U) (fun _ => 1) l := by
  funext U
  simp only [reading,action,Frame.observe_measured,map_smul,smul_eq_mul,one_mul]

def balanced : Prop :=
  (∀ U, HasDerivAt (fun t => s.reading x c l (R.flow.move t U)) (s.rate R x c l U) 0) ∧
    Integrable (s.rate R x c l) (linkMeasure r.geometry.n) ∧
    (∫ U, s.rate R x c l U ∂linkMeasure r.geometry.n) = 0

end XuGap.Measured.Sources
namespace XuGap.Measured

variable (r : XuGap.ActualU1FiniteRegulator) {I : Type} {R : LinkRotation r.geometry.n}
    (s : External r.geometry.n I) (h : s.Smooth R) {x dx : Word r}
    {c : r.gaugeConfig → ℂ} (l : List I)

theorem rate_equation (hx : Carried R x dx) (hc : ∀ U, WilsonOpen U → Along R.flow c U) :
    (linkSources r s h).rate R x c l =
      normalizedLink r s l R (fun U => c U • x U)
        (fun U => c U • dx U + velocity R.flow c U • x U) := by
  rw [Sources.rate,Sources.scalar_word]
  exact funext fun U => (measured_link_derivative r s h l (hx.scale hc) U).deriv

theorem balanced_reading (hx : Travels R x) (hc : ∀ U, WilsonOpen U → Along R.flow c U) :
    (linkSources r s h).balanced R x c l := by
  obtain ⟨dx,hx⟩ := hx
  rw [Sources.balanced,rate_equation r s h l hx hc]
  refine ⟨?_,(normalized_link_ward r s h l (hx.scale hc)).2⟩
  rw [Sources.scalar_word]
  exact measured_link_derivative r s h l (hx.scale hc)

theorem scalar_hit {g : SourceRow r} (hg : TestPath R g)
    (hc : ∀ U, WilsonOpen U → Along R.flow c U) (i : Fin l.length)
    (U : r.gaugeConfig) (hu : WilsonOpen U) :
    Along R.flow (fun V => c V * (linkSources r s h).phase g l i V) U :=
  (hc U hu).times ((linkSources r s h).phase_along (fun k V hv => (h V hv).1 k)
    (fun k V hv => (h V hv).2.1 k) hg l i U hu)

#print axioms XuGap.Measured.Sources.rate
#print axioms XuGap.Measured.Sources.scalar_word
#print axioms XuGap.Measured.Sources.balanced
#print axioms XuGap.Measured.rate_equation
#print axioms XuGap.Measured.balanced_reading
#print axioms XuGap.Measured.scalar_hit

end XuGap.Measured
