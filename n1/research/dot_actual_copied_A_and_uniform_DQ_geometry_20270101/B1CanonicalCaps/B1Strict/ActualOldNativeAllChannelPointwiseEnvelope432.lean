import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeAllChannelActualReadSupport432
import ActualOldNativeAllChannelAnchorShell432
import ActualOldNativeCanonicalWeightedEllBoth432

/-! Actual all-channel copied affine producer. A local exact DF/DQ
support radius and literal derivative cap give exponential envelopes.
The actual same ell convolution is bounded at its physical anchor.
The √(1/384) multiplier appears exactly once; inactive rows only
decrease. Support geometry, actual DQ price and ell contour are
separate named original suppliers. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeInverseShell851
  XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2200000

theorem actualOldNativeLocalEnvelope432(x B lam R d:ℝ)(hB:0≤B)(hlam:0≤lam)
    (h:|x|≤B)(hS:x≠0→d≤R):
    |x|≤B*Real.exp (lam*R)*Real.exp (-lam*d):=by
  by_cases hx:x=0
  · rw [hx,abs_zero];positivity
  · refine h.trans ?_
    rw [mul_assoc,←Real.exp_add]
    apply le_mul_of_one_le_right hB
    apply Real.one_le_exp_iff.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hS hx) hlam]

theorem actualOldNativeEllConvolutionEnvelope432 {P U:Type}[PseudoMetricSpace P][Fintype U]
    (a c:P)(b:U→P)(ell D:U→ℝ)(lam E B:ℝ)(hlam:0≤lam)(hB:0≤B)
    (hEll:∑u:U,|ell u| *Real.exp (lam*dist a (b u))≤E)
    (hD:∀u,|D u|≤B*Real.exp (-lam*dist (b u) c)):
    |∑u:U,ell u*D u|≤E*B*Real.exp (-lam*dist a c):=by
  calc
    _≤∑u:U,|ell u*D u|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑u:U,(|ell u| *Real.exp (lam*dist a (b u)))*(B*Real.exp (-lam*dist a c)):=by
      apply Finset.sum_le_sum
      intro u _
      rw [abs_mul]
      have hE:Real.exp (-lam*dist (b u) c)≤
          Real.exp (lam*dist a (b u))*Real.exp (-lam*dist a c):=by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ht:=mul_le_mul_of_nonneg_left (dist_triangle a (b u) c) hlam
        linarith
      exact (mul_le_mul_of_nonneg_left (hD u) (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hB) (abs_nonneg _)).trans_eq (by ring))
    _≤_:=by
      rw [←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hEll (mul_nonneg hB (Real.exp_nonneg _))).trans_eq (by ring)

variable {N M:ℕ+}
local instance b1Aff432N0 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1Aff432M0 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1Aff432Metric0 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldDirectCol432 N
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1Aff432Nonempty0 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "X" h:arg =>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut h
local notation "Af" h:arg f:arg =>nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1)
local notation "An" h:arg e:arg =>toNativeSite (actualOldNativeAffineSignedSite432 h e.1)
local notation "Ac" q:arg =>actualOldNativePhysicalColumnAnchor432 N M step.L q
local notation "Ra"=>actualOldNativeAllChannelRowAnchor432 N M step.L
local notation "DF" h:arg f:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q
local notation "DQ" h:arg e:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q

theorem actualOldNativeAllChannelCanonicalEnvelope432
    (lam E BQ RF RQ:ℝ)(hlam:0≤lam)(hE:0≤E)(hBQ:0≤BQ)
    (hF:∀h (f:RegisteredFace N.val) (q:Col),actualOldNativeAffineSignedStoredInv432 h q.1∈actualOldOrdinaryFacePotential432 f→
      dist (Af h f) (Ac q)≤RF)
    (hN:∀h (e:Link M.val)(q:Col),let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
      actualOldNativeAffineSignedStoredInv432 h q.1∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis→
      dist (An h e) (Ac q)≤RQ)
    (hD:∀h e c q,|actualOldDirectReferenceDQValue432 N (Us h)
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e) c q|≤BQ)
    (hEll:∀h f c,∑u:RegisteredFace N.val×Fin 3,|(X h).ell (f,c) u| *
      Real.exp (lam*dist (Af h f) (Af h u.1))≤E):
    let F0:=12*Real.exp (lam*RF)
    let N0:=3*BQ*Real.exp (lam*RQ)
    let B0:=Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0
    ∀i:Row,∀q:Col,|(A).L i q|≤
      Real.sqrt (1/384:ℝ)*B0*Real.exp (-lam*dist (Ra i) (Ac q)):=by
  intro F0 N0 B0
  have hF0:0≤F0:=by unfold F0;positivity
  have hN0:0≤N0:=by unfold N0;positivity
  have hB0:0≤B0:=by unfold B0;positivity
  have hdF:∀h f c q,|DF h f c q|≤F0*Real.exp (-lam*dist (Af h f) (Ac q)):=by
    intro h f c q
    exact actualOldNativeLocalEnvelope432 _ 12 lam RF _ (by norm_num) hlam
      (actualOldNativeAllChannelPhysicalDFAbs432 (step:=step) V h f c q)
      (fun hn=>hF h f q (by by_contra hh;exact hn (actualOldNativeAllChannelPhysicalDFOutside432 (step:=step) V h f c q hh)))
  have hdQ:∀h e c q,|DQ h e c q|≤N0*Real.exp (-lam*dist (An h e) (Ac q)):=by
    intro h e c q
    exact actualOldNativeLocalEnvelope432 _ (3*BQ) lam RQ _ (by positivity) hlam
      (actualOldNativeAllChannelPhysicalDQAbsFromSameSource432 (hNM:=hNM) V h T e c q BQ hBQ (hD h e c))
      (fun hn=>hN h e q (by by_contra hh;exact hn (actualOldNativeAllChannelPhysicalDQOutside432 (hNM:=hNM) V h T e c q hh)))
  have hconv:∀h f c q,|∑u:RegisteredFace N.val×Fin 3,(X h).ell (f,c) u*DF h u.1 u.2 q|≤
      E*F0*Real.exp (-lam*dist (Af h f) (Ac q)):=by
    intro h f c q
    exact actualOldNativeEllConvolutionEnvelope432 (Af h f) (Ac q) (fun u:RegisteredFace N.val×Fin 3=>Af h u.1)
      ((X h).ell (f,c)) (fun u=>DF h u.1 u.2 q) lam E F0 hlam hF0 (hEll h f c)
        (fun u=>hdF h u.1 u.2 q)
  intro i q
  rcases i with ⟨h,i|i⟩
  · rcases i with ⟨f,i,c⟩
    unfold actualOldNativeAllChannelCanonicalSelectedRows432 actualOldNativeAllChannelSelectedAffineRows432
    dsimp only
    split
    · unfold actualOldNativeAllChannelRawL432
      dsimp only
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      by_cases hi:i=0
      · simp only [hi,if_true]
        rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdF h f c q) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans ?_
        change _≤Real.sqrt (1/384:ℝ)*B0*Real.exp (-lam*dist (Af h f) (Ac q))
        have hb:Real.sqrt row.cdfine*F0≤B0:=by unfold B0; linarith [mul_nonneg hE hF0,mul_nonneg (Real.sqrt_nonneg step.κ) hN0]
        calc
          _=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0)*Real.exp (-lam*dist (Af h f) (Ac q)):=by ring
          _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
      · simp only [hi,if_false]
        refine (mul_le_mul_of_nonneg_left (hconv h f c q) (Real.sqrt_nonneg _)).trans ?_
        change _≤Real.sqrt (1/384:ℝ)*B0*Real.exp (-lam*dist (Af h f) (Ac q))
        have hb:E*F0≤B0:=by unfold B0; linarith [mul_nonneg (Real.sqrt_nonneg row.cdfine) hF0,mul_nonneg (Real.sqrt_nonneg step.κ) hN0]
        calc
          _=Real.sqrt (1/384:ℝ)*(E*F0)*Real.exp (-lam*dist (Af h f) (Ac q)):=by ring
          _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    · rw [abs_zero];positivity
  · rcases i with ⟨e,c⟩
    unfold actualOldNativeAllChannelCanonicalSelectedRows432 actualOldNativeAllChannelSelectedAffineRows432
    dsimp only
    split
    · unfold actualOldNativeAllChannelRawL432
      dsimp only
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdQ h e c q) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans ?_
      change _≤Real.sqrt (1/384:ℝ)*B0*Real.exp (-lam*dist (An h e) (Ac q))
      have hb:Real.sqrt step.κ*N0≤B0:=by unfold B0; linarith [mul_nonneg (Real.sqrt_nonneg row.cdfine) hF0,mul_nonneg hE hF0]
      calc
        _=Real.sqrt (1/384:ℝ)*(Real.sqrt step.κ*N0)*Real.exp (-lam*dist (An h e) (Ac q)):=by ring
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    · rw [abs_zero];positivity

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalEnvelope432
