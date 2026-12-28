import GradedSpacelike
import EdgeEquator
import OrderedDisplacement

/-! # Individual positive-time products at a fixed spacelike displacement -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v w : ℂ} {U T : V}

theorem radial_product (same : q.physical = Z₀.fields.susy)
    (hd : 0 < d) (x : FourMomentum) (hx : 0 < x.1)
    (ha : ∀ e, 0 < e → A.block e + v • s.P e = C₀.full U e)
    (hb : ∀ e, 0 < e → B.block e + w • s.P e = C₀.full T e) :
    sep_order C₀ x d U T =
      edgeLift J d x * edgeInterior m₀ A B v w (edgePlace x) (-edgePlace x) d x.1 *
        edgeLift J d x := by
  have hc := (heat_shared P₀ q same).1
  have h₁ := (edgeInterior_limit g₀ q.positive hc hd A B v w (edgePlace x) (-edgePlace x) hx).1
  let E := edgeLift J d x
  apply tendsto_nhds_unique ((cross_limit C₀ U T x hx.ne' d).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ((h₁.const_mul E).mul_const E).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact edge_half_value q same hd x hx (ha _ hi) (hb _ hi) hi

include q in
theorem radial_boundary (same : q.physical = Z₀.fields.susy)
    (hd : 0 < d) (loc : P₀.Local g₀ q.positive hookTests) {a b : Λ}
    (hp : gradePhase (P₀.parity a) (P₀.parity b) = 1 ∨ v = 0 ∧ w = 0)
    (ha : ∀ e, 0 < e → (P₀.point a).block e + v • s.P e = C₀.full U e)
    (hb : ∀ e, 0 < e → (P₀.point b).block e + w • s.P e = C₀.full T e)
    {α : Type} {p : Filter α} {x : α → FourMomentum} {y : FourMomentum}
    (hx : Tendsto x p (𝓝 y)) (hy : y.1 = 0) (ht : ∀ᶠ i in p, 0 < (x i).1)
    (sep : |edgePlace y 0 - (-edgePlace y) 0| < ‖space (edgePlace y)-space (-edgePlace y)‖) :
    Tendsto (fun i => sep_order C₀ (x i) d U T) p
      (𝓝 (edgeSpatial g₀ q.positive (P₀.point a) (P₀.point b) v w (edgePlace y) (-edgePlace y) d)) := by
  obtain ⟨hc,_,hT⟩ := heat_shared P₀ q same
  have h0 : Tendsto (fun i => (x i).1) p (𝓝 0) := by
    rw [← hy]
    exact (continuous_fst.tendsto y).comp hx
  have hE := edgeLift_lim J hd h0
  have hu := (edgePlace_cont.tendsto y).comp hx
  have h₁ : Tendsto (fun i => edgeInterior m₀ (P₀.point a) (P₀.point b) v w
      (edgePlace (x i)) (-edgePlace (x i)) d (x i).1) p
      (𝓝 (edgeSpatial g₀ q.positive (P₀.point a) (P₀.point b) v w (edgePlace y) (-edgePlace y) d)) := by
    rcases hp with hp|⟨rfl,rfl⟩
    · exact edge_spacelike g₀ q.positive hc hd hT (Z₀.generators 0) loc hp v w hu hu.neg sep h0 ht
    exact graded_spacelike (a := a) (b := b) g₀ q.positive hc hd hT
      (Z₀.generators 0) loc hu hu.neg sep h0 ht
  have h := (hE.mul h₁).mul hE
  simp only [one_mul,mul_one] at h
  refine h.congr' ?_
  filter_upwards [ht] with i hi
  exact (radial_product q same hd (x i) hi ha hb).symm

theorem radial_ray (same : q.physical = Z₀.fields.susy)
    (hd : 0 < d) (loc : P₀.Local g₀ q.positive hookTests) {a b : Λ}
    (hp : gradePhase (P₀.parity a) (P₀.parity b) = 1 ∨ v = 0 ∧ w = 0)
    (ha : ∀ e, 0 < e → (P₀.point a).block e + v • s.P e = C₀.full U e)
    (hb : ∀ e, 0 < e → (P₀.point b).block e + w • s.P e = C₀.full T e)
    {α : Type} {p : Filter α} {u : α → Momentum} {z : Momentum}
    (hz : ‖z‖ = 1) (h₀ : z 0 = 0) (t : ℝ) (hu : Tendsto u p (𝓝 z))
    (ht : ∀ᶠ i in p, 0 < u i 0) :
    let y := ordered_coordinates t z
    Tendsto (fun i => sep_order C₀ (ordered_coordinates t (u i)) d U T) p
      (𝓝 (edgeSpatial g₀ q.positive (P₀.point a) (P₀.point b) v w (edgePlace y) (-edgePlace y) d)) := by
  apply radial_boundary q same hd loc hp ha hb (((ordered_coordinates t).continuous.tendsto z).comp hu)
    (by simp [ordered_components,h₀]) _ (edge_separated hz h₀ t)
  filter_upwards [ht] with i hi
  rw [Function.comp_apply,ordered_components]
  exact mul_pos (Real.exp_pos _) hi

#print axioms XuGap.EnergyUnits.radial_product
#print axioms XuGap.EnergyUnits.radial_boundary
#print axioms XuGap.EnergyUnits.radial_ray

end EnergyUnits
end XuGap
