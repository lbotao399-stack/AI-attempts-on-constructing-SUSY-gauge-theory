import SeaWidths.Envelope
import SeaWidths.Slots
import SeaWidths.Combine
import SeaWidths.Borel

/-! One local Borel component and the entire packet roster. This step is taken before applying any spectator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {ι κ : Type*} {T : Roster s.reference.geometry.n ι κ} {W : ℝ}
    {B r : ι → ℕ} {P : ι → ℝ}
variable {f w : Family s} {A p E d H : ℝ} {L : ℕ}

theorem path_control (h : Collection s T B r P W) (hl : overlap T L) :
    Controlled s (assembled T) (Real.sqrt (L * W * s.reference.spacing)) :=
  ⟨(assembled_cont T).measurable,fun U _ => on_draw h hl U⟩

theorem full_control (h : Collection s T B r P W) (hl : overlap T L)
    (hf : Controlled s f A) :
    Controlled s (assembled T + f) (Real.sqrt (L * W * s.reference.spacing) + A) :=
  control_add (path_control h hl) hf

include hs in
theorem local_price (h : Collection s T B r P W) (hl : overlap T L)
    (hf : Controlled s f A) (hp : budget s f ≤ p)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (he : charge (s:=s) T B r P d E) (hne : 0 ≤ E) :
    budget s (assembled T + f) ≤ (Real.sqrt (W * E) + Real.sqrt p)^2 :=
  combine hs (path_control h hl) hf (joint_price hs h h₁ hd he hne) hp

include hs in
theorem local_variation (h : Collection s T B r P W) (hl : overlap T L)
    (hf : Controlled s f A) (hp : budget s f ≤ p)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (he : charge (s:=s) T B r P d E) (hne : 0 ≤ E)
    (hw : Controlled s w H) (hH : 0 ≤ H) :
    readTV s (assembled T + f) w ≤
      H * ((Real.sqrt (W * E) + Real.sqrt p) / Real.sqrt s.mass) := by
  have hb := two_bound hs (full_control h hl hf) hw hH
    (local_price hs h hl hf hp h₁ hd he hne)
  rwa [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by positivity)] at hb

#print axioms XuGap.SeaWidths.path_control
#print axioms XuGap.SeaWidths.full_control
#print axioms XuGap.SeaWidths.local_price
#print axioms XuGap.SeaWidths.local_variation

end XuGap.SeaWidths
