import XuGap.ActualTransferBoostGeometry
import XuGap.ActualTransverseCrop
import XuGap.ContinuumSector
noncomputable section
open Real
open scoped InnerProductSpace
namespace XuGap
def actualLongitudinalAxis:Spatial:=EuclideanSpace.single (2:Fin 3) 1
theorem actualLongitudinalAxis_norm:‖actualLongitudinalAxis‖=1:=by simp [actualLongitudinalAxis]
theorem actualLongitudinalBoost_time (t:ℝ) (p:FourMomentum):
    (rapidityMap actualLongitudinalAxis t p).1=boostTime t (jointVector p):=by
  unfold rapidityMap actualLongitudinalAxis boostTime
  have h:⟪p.2,EuclideanSpace.single (2:Fin 3) (1:ℝ)⟫_ℝ=p.2 2:=by rw [real_inner_comm,EuclideanSpace.inner_single_left];simp
  change (t*(p.1-⟪p.2,EuclideanSpace.single (2:Fin 3) (1:ℝ)⟫_ℝ)+(p.1+⟪p.2,EuclideanSpace.single (2:Fin 3) (1:ℝ)⟫_ℝ)/t)/2=_
  rw [h]
  change (t*(p.1-p.2 2)+(p.1+p.2 2)/t)/2=((p.1+p.2 2)/t+t*(p.1-p.2 2))/2
  ring
theorem actualLongitudinalBoost_transverse (t:ℝ) (p:FourMomentum):
    (rapidityMap actualLongitudinalAxis t p).2 0=p.2 0∧
      (rapidityMap actualLongitudinalAxis t p).2 1=p.2 1:=by
  unfold rapidityMap actualLongitudinalAxis
  simp only [PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single_apply,Pi.single_apply]
  simp [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]
theorem actualTransverseCrop_one (E:ℝ) (hE:0≤E) (a b c d:ℝ) (p:FourMomentum)
    (hf:‖p.2‖≤p.1) (h1:p.1≤E) (ha:a≤p.2 0) (hb:p.2 0≤b) (hc:c≤p.2 1) (hd:p.2 1≤d):
    actualTransverseCropSymbol E hE a b c d p=1:=by
  have hc1:(actualCutCoord E hE 1 p:ℝ)=p.2 0:=by
    simp only [actualCutCoord,momentumSymbol,if_pos (show ‖p.2‖≤p.1∧p.1≤E from ⟨hf,h1⟩),Complex.ofReal_re]
    change component (Fin.succ (0:Fin 3)) p=p.2 0
    rw [component_succ]
  have hc2:(actualCutCoord E hE 2 p:ℝ)=p.2 1:=by
    simp only [actualCutCoord,momentumSymbol,if_pos (show ‖p.2‖≤p.1∧p.1≤E from ⟨hf,h1⟩),Complex.ofReal_re]
    change component (Fin.succ (1:Fin 3)) p=p.2 1
    rw [component_succ]
  simp only [actualTransverseCropSymbol,energySymbol,if_pos h1,actualScalarIntervalSymbol,hc1,hc2,if_pos (And.intro ha hb),if_pos (And.intro hc hd),mul_one]
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S:JointSpectrum H}
 [Group L] [TopologicalSpace L] (A:LorentzAction S L)
set_option maxHeartbeats 1000000 in
theorem actualBoostedCrop_symbol {t E s L₀:ℝ} (ht:t=E*s) (hE:0<E) (hs:0<s) (hL:0≤L₀)
    (hsmall:t≤1) (a:L) (ha:A.momentum a=rapidityMap actualLongitudinalAxis t)
    (p:FourMomentum) (hp:‖p.2‖≤p.1) (hcut:p.1≤E*L₀):
    actualTransverseCropSymbol (L₀/s) (div_nonneg hL hs.le) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) (A.momentum a p)=1:=by
  have hCone:=A.cone a p hp
  have hEnergy:(A.momentum a p).1≤L₀/s:=by
    rw [ha,actualLongitudinalBoost_time,ht]
    exact (actualTransferBoost_input_ratio hE hs (ht ▸ hsmall) (by
      change |p.2 2|≤p.1
      exact (by rw [←Real.norm_eq_abs]; exact (PiLp.norm_apply_le p.2 _).trans hp)) hcut).2
  obtain ⟨h0,h1⟩:=actualLongitudinalBoost_transverse t p
  have hc0:|(A.momentum a p).2 0|≤E*L₀:=by
    rw [ha,h0,←Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le p.2 _).trans hp).trans hcut
  have hc1:|(A.momentum a p).2 1|≤E*L₀:=by
    rw [ha,h1,←Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le p.2 _).trans hp).trans hcut
  exact actualTransverseCrop_one _ _ _ _ _ _ _ hCone hEnergy
    (abs_le.mp hc0).1 (abs_le.mp hc0).2 (abs_le.mp hc1).1 (abs_le.mp hc1).2
set_option maxHeartbeats 1000000 in
theorem actualBoostedCrop_input {E s L₀:ℝ} (hE:0<E) (hs:0<s) (hL:0≤L₀)
    (hsmall:E*s≤1) (a:L) (ha:A.momentum a=rapidityMap actualLongitudinalAxis (E*s)) (v:H):
    S.read (actualTransverseCropSymbol (L₀/s) (div_nonneg hL hs.le) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀))
      ((A.motion a).W (S.cut (E*L₀) v))=(A.motion a).W (S.cut (E*L₀) v):=by
  let f:=actualTransverseCropSymbol (L₀/s) (div_nonneg hL hs.le) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀)
  have hf:BoundedSymbol f:=actualTransverseCrop_bounded _ _ _ _ _ _
  rw [(A.motion a).implement f hf]
  congr 1
  change S.read (f∘A.momentum a) (S.read (energySymbol (E*L₀)) v)=S.read (energySymbol (E*L₀)) v
  have hg:BoundedSymbol (f∘A.momentum a):=⟨hf.1.comp (A.motion a).continuous.measurable,
    ⟨hf.2.choose,fun p=>hf.2.choose_spec _⟩⟩
  rw [←ContinuousLinearMap.mul_apply,←S.mul hg (energySymbol_bounded _)]
  have hEq (p:FourMomentum) (hp:‖p.2‖≤p.1):
      (f∘A.momentum a) p * energySymbol (E*L₀) p=energySymbol (E*L₀) p:=by
    by_cases h:p.1≤E*L₀
    · rw [energySymbol,if_pos h,mul_one]
      exact actualBoostedCrop_symbol A rfl hE hs hL hsmall a ha p hp h
    · simp [energySymbol,h]
  exact DFunLike.congr_fun (S.congr (hg.product (energySymbol_bounded _)) (energySymbol_bounded _) hEq) v

#print axioms XuGap.actualTransverseCrop_one
#print axioms XuGap.actualLongitudinalAxis_norm
#print axioms XuGap.actualLongitudinalBoost_time
#print axioms XuGap.actualLongitudinalBoost_transverse
#print axioms XuGap.actualBoostedCrop_symbol
#print axioms XuGap.actualBoostedCrop_input
end XuGap
