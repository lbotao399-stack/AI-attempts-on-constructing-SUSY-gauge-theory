import ActualOldReverseSignedAnnularPhysicalAnchorCount432
import ActualOldReverseAnnularPhysicalDelay432

/-! Corrected actual old signed-chart annular delay: all three
physical anchor count inputs use actual transported oriented
initial sites, SAME numerical X rows. Original exact delayed
Taylor products unchanged, no chart-to-physical shortcut.
Source-only. -/
namespace XuGap.ActualOldReverseSignedAnnularPhysicalDelay432
open scoped BigOperators
open ActualOldReverseSignedAnnularPhysicalAnchorCount432
  ActualOldReverseAnnularPhysicalDelay432 ActualOwnerDelayedTaylorAbsorption851
  ActualWeightedAnnularNative851 ActualPhysicalRowPriceBinding851
  ActualGeneratedSeedGeometry851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851 ActualSelectedEnergyRoster851
  ActualCompulsoryOwnerFinal851 ActualOwnerEnergyBinding851 NativeSchwartz
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
variable {Seed F B C K:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][DecidableEq F][DecidableEq C]

theorem actualOldReverseSignedAnnularPhysicalDelay432
    (X:H→Input (n:=N.val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)
    (hL:0<L)(hn:N.val=L*M.val)(hb:200*r≤(b:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (B0:ℝ)(hB0:0≤B0)(hbr:(b:ℝ)≤B0*r)
    (hFine:∀h,Function.Injective (fun p:F=>((X h).fx p,(X h).fμ p,(X h).fν p)))
    (hNoise:∀h,Function.Injective (X h).bond)
    (hCoarse:∀h,Function.Injective (fun q:C=>((X h).cx q,(X h).cμ q,(X h).cν q)))
    (A E V Dm Dg t A0 E0 V0 M0 G0 tail c:ℝ)
    (hA:0≤A)(hE:0≤E)(hV:0≤V)(hDm:0≤Dm)(hDg:0≤Dg)
    (ht:0≤t)(hTail:0≤tail)
    (hA0:0≤A0)(hE0:0≤E0)(hV0:0≤V0)(hM0:0≤M0)(hG0:0≤G0)
    (hA':A≤A0*t)(hE':E≤E0*(r^2*t^2+tail))(hV':V≤V0*t)
    (hM':Dm≤M0*(r^2*t^2+tail))(hG':Dg≤G0*(r*t+tail))
    (hCdc:∀h,0≤(X h).cdc)(hTc:∀h,0≤(X h).tc ∧ (X h).tc≤2*t)
    (hAffine:9*A0*E0*actualOldAnnularCountConstant432 L Ninc B0*r^4*(r^2*t^2+tail)≤(c/16)*t)
    (hQuartic:∀h,2*(X h).cdc*actualOldAnnularCountConstant432 L Ninc B0*r^4*t^2≤c/16)
    (hMismatch:6*V0*M0*actualOldAnnularCountConstant432 L Ninc B0*r^4*(r^2*t^2+tail)≤(c/16)*t)
    (hDefect:3*V0^2*G0*actualOldAnnularCountConstant432 L Ninc B0*r^4*(r*t+tail)≤c/16)
    (h:H):
    annularPhysicalLoss X
      (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
      (fun h p=>nativeCenteredParent (m:=M.val) L (actualOldSignedNativeOrientedStart432 cutF h ((X h).fx p)))
      (fun h q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h ((X h).bond q).1))
      (fun h q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h ((X h).cx q)))
      A E V Dm Dg h≤c*t^2*(nativeOwnerCount sites r C0:ℝ)/4:=by
  classical
  let out:=outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)
  let fCount:ℕ:=(rawOwned out (fun p=>nativeCenteredParent (m:=M.val) L (actualOldSignedNativeOrientedStart432 cutF h ((X h).fx p)))).card
  let bCount:ℕ:=(rawOwned out (fun q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h ((X h).bond q).1))).card
  let cCount:ℕ:=(rawOwned out (fun q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h ((X h).cx q)))).card
  let N:=nativeOwnerCount sites r C0
  let C0':=actualOldAnnularCountConstant432 L Ninc B0
  have hC0':0≤C0':=by unfold C0' actualOldAnnularCountConstant432; positivity
  have hcounts:=actualOldReverseSignedAnnularPhysicalCounts432 (X h) cutF cutC h sites r C0 b Ninc L
      hL hn hb hi (hFine h) (hNoise h) (hCoarse h)
  have hb4:(2*(b:ℝ)+1)^4≤(2*B0+1)^4*r^4:=by
    have hh:2*(b:ℝ)+1≤(2*B0+1)*r:=by nlinarith only [hbr,hr]
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : 0≤2*(b:ℝ)+1) hh 4
  have hC:(L:ℝ)^4*16*(Ninc:ℝ)*(2*(b:ℝ)+1)^4*(N:ℝ)≤C0'*r^4*(N:ℝ):=by
    have hcap:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb4 (show 0≤(L:ℝ)^4*16*(Ninc:ℝ) by positivity))
      (show 0≤(N:ℝ) by positivity)
    exact hcap.trans_eq (by unfold C0' actualOldAnnularCountConstant432; ring)
  have hf:(fCount:ℝ)≤C0'*r^4*(N:ℝ):=by
    apply le_trans _ hC
    exact_mod_cast hcounts.1
  have h16:16≤(L:ℝ)^4*16:=by
    have h1:1≤(L:ℝ):=by exact_mod_cast hL
    have hp:(1:ℝ)^4≤(L:ℝ)^4:=pow_le_pow_left₀ (by norm_num) h1 4
    norm_num at hp
    linarith
  have hbc:(bCount:ℝ)≤C0'*r^4*(N:ℝ):=by
    have hh:(bCount:ℝ)≤4*((Ninc:ℝ)*(2*(b:ℝ)+1)^4*(N:ℝ)):=by exact_mod_cast hcounts.2.1
    refine hh.trans (le_trans _ hC)
    nlinarith only [mul_le_mul_of_nonneg_right (show 4≤(L:ℝ)^4*16 by linarith)
      (show 0≤(Ninc:ℝ)*(2*(b:ℝ)+1)^4*(N:ℝ) by positivity)]
  have hcc:(cCount:ℝ)≤C0'*r^4*(N:ℝ):=by
    have hh:(cCount:ℝ)≤16*((Ninc:ℝ)*(2*(b:ℝ)+1)^4*(N:ℝ)):=by exact_mod_cast hcounts.2.2
    refine hh.trans (le_trans _ hC)
    nlinarith only [mul_le_mul_of_nonneg_right h16
      (show 0≤(Ninc:ℝ)*(2*(b:ℝ)+1)^4*(N:ℝ) by positivity)]
  exact actualAnnularDelayedReserve A E V Dm Dg (X h).cdc (X h).tc t r
    A0 E0 V0 M0 G0 tail C0' c N fCount bCount cCount
    hA hE hV hDm hDg (hCdc h) ht (hTc h).1 (by linarith) hTail
    hA0 hE0 hV0 hM0 hG0 hC0' hA' hE' hV' hM' hG' (hTc h).2
    hf hbc hcc hAffine (hQuartic h) hMismatch hDefect
end
end XuGap.ActualOldReverseSignedAnnularPhysicalDelay432
