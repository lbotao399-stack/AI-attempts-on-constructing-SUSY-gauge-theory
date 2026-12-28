import EdgeSpacelike
import HeatMatch

/-! # Midpoint translations and the two exterior Euclidean energy factors -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

def edgePlace (x : FourMomentum) := coordinates (jointVector (0,(-1/2:ℝ) • x.2))

def edgeShift (J : JointSpectrum H) (x : FourMomentum) := J.U (0,(-1/2:ℝ) • x.2)

def edgeReturn (J : JointSpectrum H) (x : FourMomentum) := J.U (0,(1/2:ℝ) • x.2)

def edgeLift (J : JointSpectrum H) (d : ℝ) (x : FourMomentum) :=
  edgeEnd J d (↑(-x.1/2))

theorem edgePlace_cont : Continuous edgePlace := by
  exact coordinates.continuous.comp (jointVector.continuous.comp
    (show Continuous (fun x : FourMomentum => ((0,(-1/2:ℝ) • x.2) : FourMomentum)) by fun_prop))

omit [CompleteSpace H] in
theorem edge_middle (J : JointSpectrum H) (x : FourMomentum) (hx : 0 < x.1) :
    edgeReturn J x * edgeWave J x.1 * edgeReturn J x = J.read (euclidean_wave x) := by
  have h : 0 ≤ (x.1:ℂ).re := hx.le
  have hc : Commute (edgeReturn J x) (edgeWave J x.1) :=
    J.borel_commute (translationWave_bounded _) (edgePhase_bounded h)
  rw [hc.eq,mul_assoc]
  unfold edgeReturn
  rw [← J.U_add,show ((0,(1/2:ℝ) • x.2) : FourMomentum)+(0,(1/2:ℝ) • x.2) = (0,x.2)
    by rw [Prod.mk_add_mk,← add_smul]; norm_num]
  unfold edgeWave JointSpectrum.U
  rw [← J.mul (edgePhase_bounded h) (translationWave_bounded _)]
  apply congrArg J.read
  funext p
  simp [edgePhase,euclidean_wave,abs_of_pos hx,Complex.ofReal_exp]

omit [CompleteSpace H] in
theorem edge_external (J : JointSpectrum H) (hd : 0 < d)
    (x : FourMomentum) (hx : 0 < x.1) :
    edgeLift J d x * J.cut d * edgeShift J x =
      J.read (external_wave x d) * J.cut d := by
  let t := ((-x.1/2:ℝ):ℂ)
  have a := edgeEndPhase_bounded hd.le t
  have b := translationWave_bounded (0,(-1/2:ℝ) • x.2)
  have c := energySymbol_bounded d
  unfold edgeLift edgeEnd edgeShift JointSpectrum.cut JointSpectrum.U
  rw [← J.mul a c,← J.mul (a.product c) b,← J.mul (external_bounded x d) c]
  apply J.congr ((a.product c).product b) ((external_bounded x d).product c)
  intro p hp
  by_cases h : p.1 ≤ d
  · have h0 := (norm_nonneg _).trans hp
    simp [energySymbol,h,external_wave,abs_of_pos hx,min_eq_right h,
      firstMoment,edgeEndPhase,max_eq_left h0,Complex.ofReal_exp,t,neg_div]
  simp [energySymbol,h]

omit [CompleteSpace H] in
theorem edge_external_right (J : JointSpectrum H) (hd : 0 < d)
    (x : FourMomentum) (hx : 0 < x.1) :
    edgeShift J x * J.cut d * edgeLift J d x =
      J.cut d * J.read (external_wave x d) := by
  have h : Commute (edgeShift J x) (edgeLift J d x) :=
    J.borel_commute (translationWave_bounded _) (edgeEndPhase_bounded hd.le _)
  have k : Commute (edgeShift J x) (J.cut d) := J.U_cut _ _
  have l : Commute (edgeLift J d x) (J.cut d) := J.cut_comm (edgeEndPhase_bounded hd.le _) _
  rw [k.eq,mul_assoc,h.eq,← mul_assoc,← l.eq,edge_external J hd x hx,
    (J.cut_comm (external_bounded x d) d).eq]

omit [CompleteSpace H] in
theorem edgeLift_lim (J : JointSpectrum H) (hd : 0 < d)
    {α : Type} {p : Filter α} {x : α → FourMomentum} (ht : Tendsto (fun i => (x i).1) p (𝓝 0)) :
    Tendsto (fun i => edgeLift J d (x i)) p (𝓝 1) := by
  have h : Tendsto (fun i => ((-(x i).1/2 : ℝ) : ℂ)) p (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (ht.neg.div_const (2:ℝ))
  have h₀ : edgeEnd J d 0 = 1 := by
    rw [edgeEnd,show edgeEndPhase d 0 = fun _ => 1 from funext fun p => by
      simp [edgeEndPhase],J.one]
  rw [← h₀]
  exact (edgeEnd_deriv J hd.le 0).continuousAt.tendsto.comp h

#print axioms XuGap.EnergyUnits.edgePlace_cont
#print axioms XuGap.EnergyUnits.edge_middle
#print axioms XuGap.EnergyUnits.edge_external
#print axioms XuGap.EnergyUnits.edge_external_right
#print axioms XuGap.EnergyUnits.edgeLift_lim

end EnergyUnits
end XuGap
