import EdgeMidpoint

/-! # The mixed Euclidean pair has the spacelike sum of both actual ordered words -/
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
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v w : ℂ} {U T : V}

theorem edge_half_value (same : q.physical = Z₀.fields.susy)
    (hd : 0 < d) (x : FourMomentum) (hx : 0 < x.1)
    (ha : A.block e + v • s.P e = C₀.full U e)
    (hb : B.block e + w • s.P e = C₀.full T e) (he : 0 < e) :
    edgeLift J d x * edgeStage J d (edgeBlock m₀ A v (edgePlace x) e)
        (edgeBlock m₀ B w (-edgePlace x) e) x.1 * edgeLift J d x =
      J.read (external_wave x d) *
        (J.cut d * C₀.full U e * J.read (euclidean_wave x) * C₀.full T e * J.cut d) *
        J.read (external_wave x d) := by
  obtain ⟨h₁,h₂⟩ := edge_motion q same x
  rw [edge_block_value _ _ _ he,edge_block_value _ _ _ he,neg_neg,ha,hb,h₁,h₂]
  exact edge_stage_moved J hd x hx _ _

theorem edge_mixed_value (same : q.physical = Z₀.fields.susy)
    (hd : 0 < d) (x : FourMomentum) (hx : 0 < x.1)
    (ha : ∀ e, 0 < e → A.block e + v • s.P e = C₀.full U e)
    (hb : ∀ e, 0 < e → B.block e + w • s.P e = C₀.full T e) :
    separated_mixed C₀ U T x d =
      edgeLift J d x * edgeInterior m₀ A B v w (edgePlace x) (-edgePlace x) d x.1 *
        edgeLift J d x +
      edgeLift J d x * edgeInterior m₀ B A w v (edgePlace x) (-edgePlace x) d x.1 *
        edgeLift J d x := by
  have hc := (heat_shared P₀ q same).1
  have h₁ := (edgeInterior_limit g₀ q.positive hc hd A B v w (edgePlace x) (-edgePlace x) hx).1
  have h₂ := (edgeInterior_limit g₀ q.positive hc hd B A w v (edgePlace x) (-edgePlace x) hx).1
  let E := edgeLift J d x
  have h := ((h₁.const_mul E).mul_const E).add ((h₂.const_mul E).mul_const E)
  apply tendsto_nhds_unique ((mixed_limit C₀ U T x hx.ne' d).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  unfold E
  rw [edge_half_value q same hd x hx (ha _ hi) (hb _ hi) hi,
    edge_half_value q same hd x hx (hb _ hi) (ha _ hi) hi]
  simp only [Function.comp_apply,ordered_mixed,ordered_pair,middle_product,map_add,Pi.add_apply]
  exact (edge_mixed_algebra _ _ _ _ _).symm

include q in
theorem edge_mixed_boundary (same : q.physical = Z₀.fields.susy)
    (hd : 0 < d) (loc : P₀.Local g₀ q.positive hookTests) {a b : Λ}
    (hp : gradePhase (P₀.parity a) (P₀.parity b) = 1)
    (ha : ∀ e, 0 < e → (P₀.point a).block e + v • s.P e = C₀.full U e)
    (hb : ∀ e, 0 < e → (P₀.point b).block e + w • s.P e = C₀.full T e)
    {α : Type} {p : Filter α} {x : α → FourMomentum} {y : FourMomentum}
    (hx : Tendsto x p (𝓝 y)) (hy : y.1 = 0) (ht : ∀ᶠ i in p, 0 < (x i).1)
    (sep : |edgePlace y 0 - (-edgePlace y) 0| < ‖space (edgePlace y)-space (-edgePlace y)‖) :
    Tendsto (fun i => separated_mixed C₀ U T (x i) d) p
      (𝓝 (edgeSpatial g₀ q.positive (P₀.point a) (P₀.point b) v w (edgePlace y) (-edgePlace y) d +
        edgeSpatial g₀ q.positive (P₀.point b) (P₀.point a) w v (edgePlace y) (-edgePlace y) d)) := by
  obtain ⟨hc,_,hT⟩ := heat_shared P₀ q same
  have h0 : Tendsto (fun i => (x i).1) p (𝓝 0) := by
    rw [← hy]
    exact (continuous_fst.tendsto y).comp hx
  have hE := edgeLift_lim J hd h0
  have hu := (edgePlace_cont.tendsto y).comp hx
  have hk : gradePhase (P₀.parity b) (P₀.parity a) = 1 := by
    simpa only [gradePhase,Bool.and_comm] using hp
  have h₁ := edge_spacelike g₀ q.positive hc hd hT (Z₀.generators 0) loc hp v w hu hu.neg sep h0 ht
  have h₂ := edge_spacelike g₀ q.positive hc hd hT (Z₀.generators 0) loc hk w v hu hu.neg sep h0 ht
  have h := ((hE.mul h₁).mul hE).add ((hE.mul h₂).mul hE)
  simp only [one_mul,mul_one] at h
  refine h.congr' ?_
  filter_upwards [ht] with i hi
  exact (edge_mixed_value q same hd (x i) hi ha hb).symm

#print axioms XuGap.EnergyUnits.edge_half_value
#print axioms XuGap.EnergyUnits.edge_mixed_value
#print axioms XuGap.EnergyUnits.edge_mixed_boundary

end EnergyUnits
end XuGap
