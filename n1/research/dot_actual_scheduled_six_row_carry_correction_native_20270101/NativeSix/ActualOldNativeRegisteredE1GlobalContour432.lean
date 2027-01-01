import ActualOldNativeRegisteredEllContourSine432
import ActualOldNativeRegisteredNoiseSineLocal432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
def actualOldNativeFineEllCap432(η K:ℝ):ℝ:=
  3*(Fintype.card HistTwo:ℝ)*K*actualOldNativeLiftGeom432 η
def actualOldNativeE1GlobalCap432(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η Ke δ:ℝ)(K:ℕ):ℝ:=
  (Real.sqrt row.cdfine+actualOldNativeFineEllCap432 η Ke)*(4*δ)+
    Real.sqrt step.κ*(1+5*(K:ℝ))*δ

theorem actualOldNativeRegisteredE1GlobalContour432
    (hNM:N.val=step.L*M.val)(T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))(δ η Ke:ℝ)(hδ:0≤δ)(hη:0<η)(hKe:0≤Ke)
    (hF:∀e∈Fweak,chord (U e)≤δ)(hC:∀e∈Cweak,chord (W e)≤δ)
    (K:ℕ)(hLK:step.L≤K)(hPair:∀x y o,(actualOrderedLiftRoute o (T.lift y-T.lift x)).length≤K)
    (hc:∀z a b,|actualPhysicalFourierCoefficient Ell z a b|≤Ke*Real.exp (-η*(canonicalRoute z).length))
    (p:InputRow (RegisteredFace N.val) (RegisteredBond M.val)):
    |actualOldNativeFlatLinearInput432 steps step row hNM T
      (actualOldNativeSineZeroField432 U Fweak) (actualOldNativeSineZeroField432 W Cweak) p|≤
        actualOldNativeE1GlobalCap432 step row η Ke δ K:=by
  have hG:0≤actualOldNativeLiftGeom432 η:=by unfold actualOldNativeLiftGeom432;positivity
  have hE:0≤actualOldNativeFineEllCap432 η Ke:=by unfold actualOldNativeFineEllCap432;positivity
  cases p with
  | inl f=>
    have hRow:=actualOldNativeSameFlatRowCap432 Ell η Ke hη hKe hc f.1.1 f.1.2 f.2.2
    have hh:=actualOldNativeRealJCurvatureSineGlobal432 steps row U Fweak δ
      (actualOldNativeFineEllCap432 η Ke) hδ hE f hF
      (by simpa [Fintype.sum_prod_type,actualOldNativeUncutEllMatrix432,actualOldNativeFineEllCap432] using hRow)
    exact hh.trans (by unfold actualOldNativeE1GlobalCap432;apply le_add_of_nonneg_right;positivity)
  | inr q=>
    have hh:=actualOldNativeRootedSineNoiseGlobal432 steps step row U W hNM T Fweak Cweak δ hδ hF hC
      K hLK q (by intro x y o; exact hPair x y o) (by intro x y o; exact hPair x y o)
    exact hh.trans (by unfold actualOldNativeE1GlobalCap432;apply le_add_of_nonneg_left;positivity)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredE1GlobalContour432
