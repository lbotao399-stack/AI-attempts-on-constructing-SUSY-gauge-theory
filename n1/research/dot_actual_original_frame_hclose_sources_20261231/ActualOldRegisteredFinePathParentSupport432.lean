import ActualOldRegisteredSixRowCutSupport432
import OriginalActualAffectedNativeFineSource851

/-! Exact actual fine canonical cutoff implies centered-parent cutoff after
L. Use Euclidean remainder (not minimal periodic path substitution).
Then compose actual M_f and fineCoef for the original affected owner.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualAffectedNativeFineSource851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualOldCenteredParentDist432(L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(x y:Site N.val)
    (hd:nativeSupDist (toNativeSite x) (toNativeSite y)≤R):
    nativeSupDist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L y)≤R/L+1:=by
  obtain ⟨z,hz,hR⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
  let c:ℤ:=((L-1)/2:ℕ)
  let v:=fun i:Fin 4=>((coord x i).val:ℤ)
  let d:=fun i=>((v i+c+z i)/(L:ℤ)-(v i+c)/(L:ℤ))
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨d,?_,?_⟩
  · funext i
    have hx:toNativeSite x i=(v i:ZMod N.val):=by simp [toNativeSite,v]
    have hy:toNativeSite y i=((v i+z i:ℤ):ZMod N.val):=by
      have hh:=congrFun hz i
      simpa [torusShift,hx,Int.cast_add] using hh.symm
    unfold torusShift d
    rw [actualOldCenteredParentLiftCoord432 L hL hNM x i (v i) hx,
      actualOldCenteredParentLiftCoord432 L hL hNM y i (v i+z i) hy]
    simp [c,Int.cast_sub]
    ring_nf
  · intro i
    have hpos:0<(L:ℤ):=by exact_mod_cast hL
    have hzz:|z i|≤(R:ℤ):=(hR i).trans (by exact_mod_cast hd)
    have he:(v i+c+z i)/(L:ℤ)=(v i+c)/(L:ℤ)+(((v i+c)%(L:ℤ)+z i)/(L:ℤ)):=by
      have hi:=Int.emod_add_ediv (v i+c) L
      conv_lhs=>rw [←hi]
      rw [show (v i+c)%(L:ℤ)+(L:ℤ)*((v i+c)/(L:ℤ))+z i=
        (v i+c)%(L:ℤ)+z i+(L:ℤ)*((v i+c)/(L:ℤ)) by ring]
      rw [Int.add_mul_ediv_left _ _ hpos.ne']
      ring
    have hrem0:=Int.emod_nonneg (v i+c) hpos.ne'
    have hrem1:=Int.emod_lt_of_pos (v i+c) hpos
    have hR0:=Int.emod_nonneg (R:ℤ) hpos.ne'
    have hR1:=Int.emod_lt_of_pos (R:ℤ) hpos
    have hReq:=Int.emod_add_ediv (R:ℤ) (L:ℤ)
    unfold d
    rw [he]
    rw [add_sub_cancel_left]
    apply abs_le.mpr
    constructor
    · apply (Int.le_ediv_iff_mul_le hpos).mpr
      have h:=abs_le.mp hzz
      push_cast
      nlinarith
    · have h:( (v i+c)%(L:ℤ)+z i)/(L:ℤ)<(R:ℤ)/(L:ℤ)+2:=by
        apply (Int.ediv_lt_iff_lt_mul hpos).mpr
        have hh:=abs_le.mp hzz
        nlinarith
      omega

local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R

theorem actualOldRegisteredFineCoefPhysicalCut432(cutF:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (hNM:N.val=step.L*M.val)(hodd:2*((step.L-1)/2)=step.L-1)
    (z:F×Fin 3)(p:FC F)(hn:fineCoef X z p≠0):
    dist (actualOldSignedFineAnchor432 (M:=M) step.L cutF h p.1.1)
      (actualOldSignedFineAnchor432 (M:=M) step.L cutF h z.1.1)≤((R/step.L+1:ℕ):ℝ):=by
  classical
  have hb:nativeSupDist (toNativeSite p.1.1) (toNativeSite z.1.1)≤R:=by
    unfold fineCoef at hn
    by_cases hp:p.2.1=0
    · simp only [hp,if_true] at hn
      have he:z=(p.1,p.2.2):=by by_contra h; exact hn (by simp [h])
      subst z
      simp [nativeSupSelf]
    · simp only [hp,if_false] at hn
      exact actualOldCanonicalGaugeCoefficientSupport432 _ U cutF R _ _ _ _ _ _ hn
  have hh:=actualOldCenteredParentDist432 step.L R step.hL hNM p.1.1 z.1.1 hb
  unfold actualOldSignedFineAnchor432
  rw [actualOldSignedNativeCenteredParent432 step.L step.hL hNM hodd,
    actualOldSignedNativeCenteredParent432 step.L step.hL hNM hodd]
  exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans hh

theorem actualOldRegisteredMfFinePathPhysicalCut432(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (h:ActualFirstSignedChannel432)(hNM:N.val=step.L*M.val)(hodd:2*((step.L-1)/2)=step.L-1)
    (z:F×Fin 3)(p:FC F)(q:CC C)(hM:X.M (.inl p) q≠0)(hF:fineCoef X z p≠0):
    dist (actualOldSignedCoarseAnchor432 cutC h q.1.1)
      (actualOldSignedFineAnchor432 (M:=M) step.L cutF h z.1.1)≤2*((R/step.L+1:ℕ):ℝ):=by
  have h1:=actualOldRegisteredMfPhysicalCut432 S step row v U Ubar W Q R cutF cutC h hNM hodd p q hM
  have h2:=actualOldRegisteredFineCoefPhysicalCut432 S step row v U Ubar W Q R cutF h hNM hodd z p hF
  rw [dist_comm] at h1
  linarith [dist_triangle (actualOldSignedCoarseAnchor432 cutC h q.1.1)
    (actualOldSignedFineAnchor432 (M:=M) step.L cutF h p.1.1)
    (actualOldSignedFineAnchor432 (M:=M) step.L cutF h z.1.1)]

end
end Step17Source.Occupied.Marked
