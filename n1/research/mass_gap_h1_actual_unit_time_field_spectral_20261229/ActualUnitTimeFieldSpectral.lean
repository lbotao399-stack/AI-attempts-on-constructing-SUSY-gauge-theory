import XuGap.ActualUnitTimeField
import XuGap.ActualUnitIntervalGroup
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces) (y:Spatial)
theorem actualUnitPointBlock_wave (g:∀ j:ℕ,BandGrid (j+1:ℝ)) (j k:ℕ) (t:ℝ):
    actualUnitPointBlock S F y j k t=(actualIntervalGroupFromSpectrum S j (g j)).actual t*
      actualUnitPointBlock S F y j k 0*(actualIntervalGroupFromSpectrum S k (g k)).actual (-t):=by
  have hh (j:ℕ) (t:ℝ):actualWindowWave S (1/2) (2*j) (((1/2:ℝ)*t) • axis 0)=
      (actualIntervalGroupFromSpectrum S j (g j)).actual t:=by
    change S.move ((1/2:ℝ)⁻¹ • (((1/2:ℝ)*t) • axis 0))*actualEnergyWindow S (1/2) (2*j)=_
    have hw:actualEnergyWindow S (1/2) (2*j)=S.resolution.band j:=
      ActualUltraPreHilbert.actualEvenWindow_half_resolution S j
    rw [hw,actualIntervalGroup_actual S j (g j),smul_smul]
    congr 2
    ring_nf
  have hneg (j:ℕ) (t:ℝ):actualWindowWave S (1/2) (2*j) (-(((1/2:ℝ)*t) • axis 0))=
      (actualIntervalGroupFromSpectrum S j (g j)).actual (-t):=by
    rw [←neg_smul,show -((1/2:ℝ)*t)=(1/2:ℝ)*(-t) by ring_nf,hh]
  have hid (j:ℕ):S.resolution.band j*S.resolution.band j=S.resolution.band j:=
    (S.slice_mul j j).trans (if_pos rfl)
  unfold actualUnitPointBlock actualPointTimeIntegrand
  rw [hh,hneg,hh,hneg,actualIntervalGroup_actual,actualIntervalGroup_actual,actualIntervalGroup_actual,actualIntervalGroup_actual]
  simp only [zero_smul,neg_zero,S.move_zero,one_mul]
  have hcomm:Commute (S.move ((-t) • axis 0)) (S.resolution.band k):=
    (actualSpectralRead_commMove S (slice_bounded k) ((-t) • axis 0)).symm
  let U:=S.move (t • axis 0)
  let V:=S.move ((-t) • axis 0)
  let P:=S.resolution.band j
  let Q:=S.resolution.band k
  let D:=physicalPoint F (2+(j:ℝ)+k) (spaceVector y)
  change U*P*D*(V*Q)=(U*P)*(P*D*Q)*(V*Q)
  have hp:P*P=P:=hid j
  have hq:Q*Q=Q:=hid k
  have hv:Q*V=V*Q:=hcomm.eq.symm
  symm
  calc
    _=U*(P*P)*D*(Q*V)*Q:=by noncomm_ring
    _=U*P*D*(V*Q)*Q:=by rw [hp,hv]
    _=U*P*D*V*(Q*Q):=by noncomm_ring
    _=_:=by rw [hq];noncomm_ring
variable {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint F e x‖≤K*(1+e)^d)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (A:TimeTest→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
 (hRead:∀ f:TimeTest,∀ u v:S.resolution.smooth,
    ⟪(u:H),(A f v:H)⟫_ℂ=∫ t:ℝ,f t*F.read (t • axis 0+spaceVector y) u v)
 (hReg:∀ f:TimeTest,ActualSeminormRegular S (A f))
theorem actualUnitTimeField_spectral:(actualUnitTimeField F y hTranslate hK hPoly A hRead hReg).Spectral:=by
  let g (j:ℕ):BandGrid (j+1:ℝ):=Classical.choice (band_grid (by positivity:0≤(j:ℝ)+1))
  exact ⟨fun j=>actualIntervalGroupFromSpectrum S j (g j),actualUnitPointBlock_wave S F y g⟩
#print axioms XuGap.actualUnitPointBlock_wave
#print axioms XuGap.actualUnitTimeField_spectral
end XuGap
