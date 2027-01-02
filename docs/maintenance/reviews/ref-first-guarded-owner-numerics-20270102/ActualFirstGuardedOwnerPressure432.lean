import ActualFirstMandatoryLiveProfiles432
import ActualFirstGeneratedOwnerPrimitiveNumerics432
import OriginalActualFullSelectedGuardedMagnitudeReserve851

/-! Same actual G/V0 and owner numerical certificate. The primitive
numerical constructor computes E,L; a scalar transport in the actual
held affine-coordinate equality cannot change either.  This lemma
exposes exact magnitude/seed subtraction without another reserve
hypothesis or a mass gap. -/
noncomputable section
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerModulus851 ActualGeneratedOwnerData851
 ActualSeedOwnerCardinality851
open scoped BigOperators

variable {Y Seed F B C K A H Fr De Tag Pr ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (β:ℂ)(z:ι→ℝ)(c0 t μ:ℝ)
variable (M:originalFullSeedComponent851 G.sites G.r→ℝ)
variable (Num:actualMandatoryLive G V β z→∀owner,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) (c0/16) t)

/-- E formula and L bound are the computed local/annular receipts
of the actual first primitive constructor. No independent magnitude
reserve should be requested from the caller. -/
theorem actualFirstGuardedPrimitiveMagnitude432
    (hc0:0≤c0)
    (hE:∀live o,(Num live o).E=c0/8*t^2*(nativeOwnerCount G.sites G.r o:ℝ)+μ/8*t*M o)
    (hL:∀live o,(Num live o).L≤c0/32*t^2*(nativeOwnerCount G.sites G.r o:ℝ)):
    ∀live:actualMandatoryLive G V β z,∀owner,
      c0/16*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ/8*t*M owner≤
      (Num live owner).E-(Num live owner).L:=by
  intro live o
  rw [hE live o]
  have hp:0≤c0/32*t^2*(nativeOwnerCount G.sites G.r o:ℝ):=by positivity
  linarith only [hL live o,hp]

end XuGap.ActualGeneratedComponentIntegrated851
