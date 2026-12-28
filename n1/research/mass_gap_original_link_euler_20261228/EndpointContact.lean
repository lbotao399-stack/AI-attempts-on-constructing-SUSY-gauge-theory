import XuGap.SusyVariation

/-!
# The link part of the Ward contact

For a word with first row u and remaining rows B, put the odd
velocity directly before u. Moving those two rows together to the
end preserves the order and gives even sign. Ordered source
differentiation acts on B and on u. The velocity slot is stationary.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01
variable (r : ActualU1FiniteRegulator) (ξ : Site r.geometry.n → Fin 4 → ℂ) (g : ℝ)
    {k : ℕ} (b : r.gaugeConfig → ℂ) (u : r.gaugeConfig → r.slots → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (l : Link r.geometry.n) (a : Fin 3)

def transportRows (V : r.gaugeConfig) : Matrix (Fin (k+2)) r.slots ℂ :=
  appendedRows (B V) (susyTransport r ξ g l a V) (u V)

theorem transportRows_speed (V : r.gaugeConfig) :
    linkRowsSpeed r l a (transportRows r ξ g u B l a) V =
      appendedRows (linkRowsSpeed r l a B V) 0
        (fun j => linkAction l a (fun W => u W j) V) := by
  ext i j
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro m
    simp only [linkRowsSpeed,Matrix.of_apply,transportRows,appendedRows,Fin.append_left]
  intro m
  simp only [linkRowsSpeed,Matrix.of_apply,transportRows,appendedRows,Fin.append_right]
  fin_cases m
  · exact susyTransport_divergence r ξ g l a V j
  rfl

def transportContact (V : r.gaugeConfig) : ℂ :=
  linkScalarTerm r l a b (transportRows r ξ g u B l a) V +
  linkSourceTerm r l a b (transportRows r ξ g u B l a) V

def transportExponent (V : r.gaugeConfig) : ℂ :=
  linkGaugeTerm r l a b (transportRows r ξ g u B l a) V +
  linkKineticTerm r l a b (transportRows r ξ g u B l a) V

variable {r b u B l a}

theorem transportRows_regular (hu : LinkRow r l a u) (hb : LinkRows r l a B) :
    LinkRows r l a (transportRows r ξ g u B l a) :=
  hb.append (susyTransport_row r ξ g l a) hu

theorem transport_continuous (h : LinkC1 l a b) (hu : LinkRow r l a u)
    (hb : LinkRows r l a B) :
    Continuous (transportContact r ξ g b u B l a) ∧
      Continuous (transportExponent r ξ g b u B l a) := by
  obtain ⟨hg,hs,hi,hk⟩ := linkReading_continuous h (transportRows_regular ξ g hu hb)
  exact ⟨hs.add hi,hg.add hk⟩

theorem transport_cancel (h : LinkC1 l a b) (hu : LinkRow r l a u)
    (hb : LinkRows r l a B) :
    (∫ V, transportContact r ξ g b u B l a V ∂linkMeasure r.geometry.n) +
      (∫ V, transportExponent r ξ g b u B l a V ∂linkMeasure r.geometry.n) = 0 := by
  have hR := transportRows_regular ξ g hu hb
  obtain ⟨hg,hs,hi,hk⟩ := linkReading_continuous h hR
  unfold transportContact transportExponent
  rw [integral_add (link_cont_integrable hs) (link_cont_integrable hi),
    integral_add (link_cont_integrable hg) (link_cont_integrable hk)]
  have he := linkEuler_integral h hR
  rw [← he]
  ac_rfl

end XuGap

#print axioms XuGap.transportRows_speed
#print axioms XuGap.transportRows_regular
#print axioms XuGap.transport_continuous
#print axioms XuGap.transport_cancel
