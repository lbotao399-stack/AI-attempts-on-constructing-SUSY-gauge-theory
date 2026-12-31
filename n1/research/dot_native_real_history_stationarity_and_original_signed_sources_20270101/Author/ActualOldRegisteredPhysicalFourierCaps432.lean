import ActualOldPhysicalFourierMomentCap432

/-! Actual registered ordinary physical caps from exact original
corrected Fourier contour coefficient bounds, not supplied
numerical M/N/ell row sums. Explicit form of the same local
Total Numeric terminal constants. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "Nsym" => restrictActualRealMomentum (actualOrdinaryN S step row)
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
local notation "Ellc" => restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot)
variable (η Kf Kn Kcomp Kfine Kcoarse:ℝ)

structure ActualOldFourierContourRateReceipts432:Prop where
  ηpos:0<η
  fineNonneg:0≤Kf
  noiseNonneg:0≤Kn
  compNonneg:0≤Kcomp
  ellFineNonneg:0≤Kfine
  ellCoarseNonneg:0≤Kcoarse
  mf:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      Kf/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ))
  mn:∀z a b,|actualPhysicalFourierCoefficient Mn z a b|≤Kn*Real.exp (-η*((canonicalRoute z).length:ℝ))
  comp:∀z a b,|actualPhysicalFourierCoefficient Nsym z a b|≤Kcomp*Real.exp (-η*((canonicalRoute z).length:ℝ))
  ellFine:∀z a b,|actualPhysicalFourierCoefficient Ell z a b|≤Kfine*Real.exp (-η*((canonicalRoute z).length:ℝ))
  ellCoarse:∀z a b,|actualPhysicalFourierCoefficient Ellc z a b|≤Kcoarse*Real.exp (-η*((canonicalRoute z).length:ℝ))

variable (A:ActualOldFourierContourRateReceipts432 S step row η Kf Kn Kcomp Kfine Kcoarse)
local notation "G" => actualOldGeometricRootCap432 η
local notation "Kdb" => (Fintype.card HistDoubledTwo:ℝ)
local notation "Kpl" => (Fintype.card HistTwo:ℝ)
local notation "Kcp" => (Fintype.card HistComplement:ℝ)

theorem actualOldAllPhysicalRegisteredFourierCaps432(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(hrsel:0<v.rsel)(hsel:v.rsel⁻¹≤η/2):
    (∀p:FC F,∑q:CC C,|X.M (.inl p) q|≤3*Kdb*Kf/(step.L:ℝ)^2*G) ∧
    (∀q:CC C,∑p:FC F,|X.M (.inl p) q|≤3*Kdb*Kf*(step.L:ℝ)^2*G) ∧
    (∀p:BC B,∑q:CC C,|X.M (.inr p) q|≤3*Kdb*Kn*G) ∧
    (∀q:CC C,∑p:BC B,|X.M (.inr p) q|≤3*4*Kn*G) ∧
    (∀p:K,∑q:CC C,|X.N p q|≤3*Kdb*Kcomp*G) ∧
    (∀q:CC C,∑p:K,|X.N p q|≤3*Kcp*Kcomp*G) ∧
    (∀p:F×Fin 3,∑q:F×Fin 3,|X.ell p q|≤3*Kpl*Kfine*G) ∧
    (∀q:F×Fin 3,∑p:F×Fin 3,|X.ell p q|≤3*Kpl*Kfine*G) ∧
    (∀p:C×Fin 3,∑q:C×Fin 3,|X.ellc p q|≤3*Kpl*Kcoarse*G) ∧
    (∀q:C×Fin 3,∑p:C×Fin 3,|X.ellc p q|≤3*Kpl*Kcoarse*G) ∧
    (∀p:C,∀a:Fin 3,∑q:C×Fin 3,|X.ellc (p,a) q|*Real.exp (X.dc p q.1/v.rsel)≤
      3*Kpl*Kcoarse*actualOldGeometricRootCap432 (η/2)):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p
    exact (actualOldPhysicalMfRowReceipt432 S step row v U Ubar W Q R p).trans
      (actualOldMixedFourierRowMomentCap432 S step row η Kf A.ηpos A.fineNonneg A.mf R _ _)
  · intro q
    exact (actualOldPhysicalMfColReceipt432 S step row v U Ubar W Q R hNM q).trans
      (actualOldMixedFourierColMomentCap432 S step row η Kf A.ηpos A.fineNonneg A.mf R _)
  · intro p
    exact (actualOldPhysicalMnRowReceipt432 S step row v U Ubar W Q R p).trans
      (actualOldSameFourierRowMomentCap432 Mn η Kn A.ηpos A.noiseNonneg A.mn (R/step.L) _)
  · intro q
    exact (actualOldPhysicalMnColReceipt432 S step row v U Ubar W Q R q).trans
      (by simpa using actualOldSameFourierColMomentCap432 Mn η Kn A.ηpos A.noiseNonneg A.mn (R/step.L)
        (registeredDoubledFace q.1.2 q.2.1))
  · intro p
    exact (actualOldPhysicalNRowReceipt432 S step row v U Ubar W Q R p).trans
      (actualOldSameFourierRowMomentCap432 Nsym η Kcomp A.ηpos A.compNonneg A.comp (R/step.L) _)
  · intro q
    exact (actualOldPhysicalNColReceipt432 S step row v U Ubar W Q R q).trans
      (actualOldSameFourierColMomentCap432 Nsym η Kcomp A.ηpos A.compNonneg A.comp (R/step.L) _)
  · intro p
    exact (actualOldPhysicalEllRowReceipt432 S step row v U Ubar W Q R p).trans
      (actualOldSameFourierRowMomentCap432 Ell η Kfine A.ηpos A.ellFineNonneg A.ellFine R _)
  · intro q
    exact (actualOldPhysicalEllColReceipt432 S step row v U Ubar W Q R q).trans
      (actualOldSameFourierColMomentCap432 Ell η Kfine A.ηpos A.ellFineNonneg A.ellFine R _)
  · intro p
    exact (actualOldPhysicalCoarseEllRowReceipt432 S step row v U Ubar W Q R p).trans
      (actualOldSameFourierRowMomentCap432 Ellc η Kcoarse A.ηpos A.ellCoarseNonneg A.ellCoarse (R/step.L) _)
  · intro q
    exact (actualOldPhysicalCoarseEllColReceipt432 S step row v U Ubar W Q R q).trans
      (actualOldSameFourierColMomentCap432 Ellc η Kcoarse A.ηpos A.ellCoarseNonneg A.ellCoarse (R/step.L) _)
  · intro p a
    exact (actualOldPhysicalCoarseEllWeightedReceipt432 S step row v U Ubar W Q R cutC p a hrsel).trans
      (actualOldWeightedEllMomentCap432 Ellc η Kcoarse v.rsel A.ηpos A.ellCoarseNonneg hrsel hsel
        A.ellCoarse (R/step.L) p.2)

end
end Step17Source.Occupied.Marked
