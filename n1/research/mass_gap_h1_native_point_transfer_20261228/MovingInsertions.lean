import D4Bridge.VariableLimit
import XuGap.OddPhysical

/-! The finite energy corner moves continuously in space. A moving point can be tested with a separate bump sequence at each site. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {e : GapScale} {r : ℝ} {p q : Bool} {D E : ℝ → H →L[ℂ] H}
variable {α : Type} {L : Filter α} {X Y : α → Spatial} {x y : Spatial}

omit [CompleteSpace H] in
theorem placed_cont (h : CoherentSlice J e D) {c : ℝ} (hc : 0 < c) :
    Continuous (fun x => J.atSite e x D c) := by
  have Hc := (J.moving_regular (D c) (mul_pos hc e.property.1).le 1).cont.comp
    (oddPlace_cont e)
  simpa only [Function.comp_def,JointSpectrum.atSite,JointSpectrum.moving,oddPlace,
    one_smul,h hc le_rfl] using Hc

theorem variable_site (d : FieldApprox Z e r p D) (hd : CoherentSlice J e D)
    (hx : Tendsto X L (𝓝 x)) (j : ℕ) :
    Tendsto (fun z : α × ℕ => ((d.A z.2).placed e (X z.1)).corner e (1+(j:ℝ)))
      (L.curry atTop) (𝓝 (J.atSite e x D (1+(j:ℝ)))) := by
  apply (variable_limit
    (fun i n => ((d.A n).placed e (X i)).corner e (1+(j:ℝ)))
    (fun i => J.atSite e (X i) D (1+(j:ℝ))) _
    (Eventually.of_forall fun i => d.placed_limit (X i) j)).mpr
  exact ((placed_cont hd (c := 1+(j:ℝ)) (by positivity)).tendsto x).comp hx

#print axioms XuGap.NativeSchwartz.placed_cont
#print axioms XuGap.NativeSchwartz.variable_site
end XuGap.NativeSchwartz
