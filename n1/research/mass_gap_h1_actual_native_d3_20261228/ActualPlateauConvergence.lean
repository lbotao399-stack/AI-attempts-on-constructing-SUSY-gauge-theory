import XuGap.ActualSpectralPlateauField
noncomputable section
open Filter Topology
namespace XuGap
open ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T:JointSpectrum H)
theorem actualEnergyPlateau_tendsto (x:T.resolution.smooth):
    Tendsto (fun n:ℕ=>(actualEnergyPlateauSmooth T n x:H)) atTop (𝓝 (x:H)):=by
  change Tendsto (fun n:ℕ=>T.read (upperEnergyRamp n 0) x) atTop (𝓝 (x:H))
  have h1 : BoundedSymbol (fun _ : FourMomentum => (1:ℂ)) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have hh := T.strong (F:=atTop) (fun n : ℕ => upperEnergyRamp n 0) (fun _ => (1:ℂ))
    (fun n => upperEnergyRamp_bounded n 0) h1
    (K:=2) (fun n p => (norm_sub_le _ _).trans (by linarith [upperEnergyRamp_bounds n 0 p,norm_one (α:=ℂ)]))
    (fun p => by
      obtain ⟨n,hn⟩ := exists_nat_ge p.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (upperEnergyRamp_one m 0 p (hn.trans (by exact_mod_cast hm))).symm) x
  simpa only [T.one,ContinuousLinearMap.one_apply] using hh
#print axioms XuGap.actualEnergyPlateau_tendsto
end XuGap
