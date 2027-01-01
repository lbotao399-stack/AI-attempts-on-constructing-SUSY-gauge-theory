import OriginalActualGeneratedOwnerData851
import OriginalActualOwnerAllFlaggedMagnitude851

/-! Attach the additional actual flagged-face magnitude reserve to the
same complete generated mandatory product. The strengthened reserve
is obtained by the preceding actual raw channel magnitude price and
unchanged annular loss. This adapter does not create that per-channel
numerical source, or any separate owner normalization. Source-only. -/
namespace XuGap.ActualGeneratedOwnerData851
open NativeSchwartz ActualGeneratedOwnerModulus851
  ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
  ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

theorem GeneratedOwnerNumerics.boundMagnitude
    {sites:Seed→Finset Y}{r:ℝ}{C0:originalFullSeedComponent851 sites r}
    {fine:H→F→Y}{noise:H→B→Y}{coarse:H→C→Y}{compl:H→K→Y}{affine:H→A→Y}
    {D:H→Rows F B C K}{w:H→ℝ}{selected:H→A→Bool}{cur mean:H→A→ℝ}{β:ℂ}
    {frozen:Finset Fr}{fsite:Fr→Y}{sg:ℂ}
    {anchorsDe:De→Finset Y}{anchorsTag:Tag→Finset Y}{anchorsPr:Pr→Finset Y}{kindPr:Pr→OriginalShortMandatoryKind851}
    {detLog:De→ℂ}{likelihood:Tag→ℝ}{profile:Pr→ℂ}{c t:ℝ}
    (g:GeneratedOwnerNumerics sites r C0 fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile c t)
    (μ M:ℝ)(hμ:0≤μ)(hM:0≤M)(ht:0<t)
    (hN:0<nativeOwnerCount sites r C0)
    (hMagnitudeReserve:c*t^2*(nativeOwnerCount sites r C0:ℝ)+μ*t*M≤g.E-g.L)
    (hr:0≤r)(hβ:0≤β.re)(hw:∀h,0≤w h)(hsum:∑h,w h=1)
    (hNoInner:∀h p,actualInnerUnionMask sites r C0 (affine h p)=true→selected h p=false):
    ‖actualGeneratedOwnerProduct sites r C0 fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖≤
      Real.exp (-β.re*c*t^2*(nativeOwnerCount sites r C0:ℝ)/2-β.re*μ*t*M/2):=by
  let N:ℝ:=nativeOwnerCount sites r C0
  have hn:0<N:=by
    change 0<(nativeOwnerCount sites r C0:ℝ)
    exact_mod_cast hN
  let c':ℝ:=c+μ*M/(t*N)
  have hc:c≤c':=by
    dsimp [c']
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hμ hM) (mul_pos ht hn).le)
  have he:c'*t^2*N=c*t^2*N+μ*t*M:=by
    dsimp [c']
    field_simp [ht.ne',hn.ne'] <;> ring
  have hReserve:c'*t^2*(nativeOwnerCount sites r C0:ℝ)≤g.E-g.L:=by
    change c'*t^2*N≤g.E-g.L
    rw [he]
    exact hMagnitudeReserve
  have hAbsorb:g.G*g.Bf+g.P*g.Bd+g.H0*g.Bt≤β.re*c'*t^2/2:=by
    have h:=mul_le_mul_of_nonneg_left hc hβ
    have h':=mul_le_mul_of_nonneg_right h (sq_nonneg t)
    linarith only [g.hAbsorb,h']
  have h:=actualGeneratedPhysicalOwnerBound sites r C0 fine noise coarse compl affine D w selected cur mean β
    frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile
    c' t g.E g.L g.G g.P g.H0 g.Bf g.Bd g.Bt hr hβ hw hsum hNoInner g.hInner g.hAnn hReserve
    g.hG g.hP g.hH g.hsg g.hdet g.hfactor g.hl0 g.hl g.hF g.hD g.hT hAbsorb
  refine h.trans_eq ?_
  apply congrArg Real.exp
  change -β.re*c'*t^2*N/2=-β.re*c*t^2*N/2-β.re*μ*t*M/2
  calc
    _=-β.re*(c'*t^2*N)/2:=by ring
    _=-β.re*(c*t^2*N+μ*t*M)/2:=by rw [he]
    _=_:=by ring

end
end XuGap.ActualGeneratedOwnerData851
#print axioms XuGap.ActualGeneratedOwnerData851.GeneratedOwnerNumerics.boundMagnitude
