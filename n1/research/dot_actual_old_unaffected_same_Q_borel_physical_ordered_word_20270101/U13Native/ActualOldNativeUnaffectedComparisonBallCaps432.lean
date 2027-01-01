import ActualOldNativeUnaffectedAnchor432
import ActualOldNativeFineComparisonBallParent432

/-! Actual no-very-large-input predicate supplies the exact original
fine comparison plaquette caps and coarse noise cap. The neighborhood
margin is stated in genuine coarse units, then proved by the actual
centered parent projection; no output plaque assumption or independent
weak field is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site

theorem actualOldNativeUnaffectedComparisonBallCaps432
    (hNM:N.val=step.L*M.val)(q:RawSite M.val)(R T:ℝ)(hT:0≤T)(D K:ℕ)
    (h:actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q R T)
    (hf:((D+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤R)
    (hn:((D+6:ℕ):ℝ)≤R):
    (∀x:RawSite M.val,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀z:RawSite N.val,nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM x))
        (toNativeSite z)≤2*step.L+2*K+4→
      ∀i j:Fin 4,chord (plaquetteGroup U z i j)≤T) ∧
    (∀e:Link M.val,nativeSupDist (toNativeSite q) (toNativeSite e.1)≤D+6→
      chord (W e*(Q e)⁻¹)≤T):=by
  constructor
  · intro x hx z hz
    have hp:=actualOldNativeFinePlaquetteComparisonParentBall432 step hNM q x D K hx z hz
    have hp':(nativeSupDist (toNativeSite q) (nativeCenteredParent (m:=M.val) step.L z):ℝ)≤((D+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ):=by exact_mod_cast hp
    exact actualOldNativeUnaffectedFinePlaquette432 S step row v U Ubar W Q cut q R T hT h z (hp'.trans hf)
  · intro e he
    have he':(nativeSupDist (toNativeSite q) (toNativeSite e.1):ℝ)≤((D+6:ℕ):ℝ):=by exact_mod_cast he
    exact actualOldNativeUnaffectedNoiseRead432 S step row v U Ubar W Q cut q R T h e (he'.trans hn)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnaffectedComparisonBallCaps432
