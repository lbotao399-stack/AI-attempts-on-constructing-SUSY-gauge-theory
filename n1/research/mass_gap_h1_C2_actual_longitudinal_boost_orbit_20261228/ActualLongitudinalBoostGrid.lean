import XuGap.ActualLongitudinalBoostOrbit
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
theorem actualOffsetPhase_add (k x z:Momentum):
    offsetPhase k x*offsetPhase k z=offsetPhase k (x+z):=by
  unfold offsetPhase
  rw [inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add]
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} [Group L] [TopologicalSpace L] (A:LorentzAction S L)
theorem actualBoostGrid_phase (t:ℝ) (a:L)
    (ha:A.momentum a=rapidityMap actualLongitudinalAxis t)
    (p q:FourMomentum) (x:Momentum) (y:Spatial):
    offsetPhase (jointVector p-jointVector q) x*
      spatialPhase (boostSpace t (jointVector p-jointVector q)) y=
    offsetPhase (jointVector p-jointVector q) (x+(A.position a).symm (spaceVector y)):=by
  rw [actualBoostSpace_sub,actualSpatialPhase_sub,
    ←actualBoostSpatial_phase A t a ha p y,←actualBoostSpatial_phase A t a ha q (-y)]
  have hn:(A.position a).symm (spaceVector (-y))= -((A.position a).symm (spaceVector y)):=by
    rw [map_neg,map_neg]
  rw [hn,←phase_product,actualOffsetPhase_add]
variable {E:ℝ} (b:BandGrid E) (Y:H→L[ℂ] H)
theorem actualBoostGrid_eval (t:ℝ) (a:L)
    (ha:A.momentum a=rapidityMap actualLongitudinalAxis t) (n:ℕ) (x:Momentum) (y:Spatial):
    (b.waves S Y 1).eval n (fun k=>offsetPhase k x*spatialPhase (boostSpace t k) y)=
      (b.waves S Y 1).eval n (fun k=>offsetPhase k (x+(A.position a).symm (spaceVector y))):=by
  rw [BandGrid.waves,enumerateWaves_eval,enumerateWaves_eval]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  simp only [BandGrid.freq,one_smul]
  exact actualBoostGrid_phase A t a ha _ _ _ _
def actualBoostGrid_orbit (he:0≤E) (t:ℝ) (a:L)
    (ha:A.momentum a=rapidityMap actualLongitudinalAxis t):
    BoostOrbit t (fun x y=> S.moving Y E 1 (x+(A.position a).symm (spaceVector y))) where
  axes:=LinearIsometryEquiv.refl ℝ _
  time _:=rfl
  waves:=b.waves S Y 1
  bound:=‖Y‖
  bounded n x y:=by
    have h:=actualBoostGrid_eval A b Y t a ha n x y
    change ‖(b.waves S Y 1).eval n (fun k=>offsetPhase k x*spatialPhase (boostSpace t k) y)‖≤_
    rw [h]
    exact b.contract S Y 1 n _
  limit x y:=by
    have h := fun n:ℕ=>actualBoostGrid_eval A b Y t a ha n x y
    change Tendsto (fun n=>(b.waves S Y 1).eval n (fun k=>offsetPhase k x*spatialPhase (boostSpace t k) y))
      atTop (𝓝 (S.moving Y E 1 (x+(A.position a).symm (spaceVector y))))
    simp_rw [h]
    exact (b.transfer S Y he (by norm_num:0≤(1:ℝ))).limit _
#print axioms XuGap.actualOffsetPhase_add
#print axioms XuGap.actualBoostGrid_phase
#print axioms XuGap.actualBoostGrid_eval
#print axioms XuGap.actualBoostGrid_orbit
end XuGap
