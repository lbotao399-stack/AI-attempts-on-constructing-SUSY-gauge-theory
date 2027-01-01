import ActualOldOwnerProfileFactors432
import ActualOldReverseHeldWeightedAffineOwnerValues432
import B7ActualOldGammaFullOwnerRoster432

/-! Literal old optional DEFAULT factor source outside all actual
global required B owners. The true optional physical key is
registered before component selection, with its genuine negative
eligibility and full hard protector arguments. Four default
types only: fine/noise partition, eligible q, broad chart.
Regular Haar analytic log is a different source. No default
factor when its required B owner already includes it. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap NativeSchwartz ActualGeneratedComponentIntegrated851
  ActualGeneratedMandatorySplit851 ActualGeneratedSeedGeometry851
  ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851
open XuGap.Sprint19
open scoped BigOperators
variable {N M:ℕ+}{Seed Z:Type}[Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val

variable (OG:ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=H)(Fr:=Link N.val)(De:=Link N.val)
  (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))
variable (OV:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=H)(De:=Link N.val)
  (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))

def actualOldOptionalIsDefault432:Pr→Bool
  | .inr (.inr (.inr (.inr _)))=>false
  | _=>true

def actualOldOptionalDefaultIsBroad432:Pr→Bool
  | .inr (.inr (.inr (.inl _)))=>true
  | _=>false

/-- Structural complement of original full mandatory queries.
A suppressed q or inactive chart has empty physical anchor
and is not eligible; any test changing suppression remains
registered in the original read graph. No numerical-zero test. -/
def actualOldOptionalDefaultRoster432:Finset Pr:=by
  classical
  exact Finset.univ.filter fun k=>
    actualOldOptionalIsDefault432 (N:=N)(M:=M) k=true∧
      (OG.anchorsPr k).Nonempty∧
      (Sum.inr (Sum.inr (Sum.inr k)):PhysicalMandatory (De:=Link N.val)
        (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr) OG.selected)∉
          originalFullMandatoryAll851 OG.sites OG.r OG.kind OG.anchors

/-- Fine/noise/q hard protectors are the actual product over
all regular physical inputs (including test-only ones).
Broad chart itself is a displacement-only factor on the full
Lie algebra and needs no extra hard multiplier. Actual hard
protector is one on the intact broad charts. -/
def actualOldOptionalDefaultValue432
    (hard:Pr→Z→ℝ)(k:actualOldOptionalDefaultRoster432 OG)(z:Z):ℂ:=
  (if actualOldOptionalDefaultIsBroad432 (N:=N)(M:=M) k.val then 1 else (hard k.val z:ℂ))*
    (OV.profile z k.val-1)

theorem actualOldOptionalDefaultNotMandatory432(k:actualOldOptionalDefaultRoster432 OG):
    (Sum.inr (Sum.inr (Sum.inr k.val)):PhysicalMandatory (De:=Link N.val)
      (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr) OG.selected)∉
      originalFullMandatoryAll851 OG.sites OG.r OG.kind OG.anchors:=by
  classical
  exact (Finset.mem_filter.mp k.property).2.2.2

theorem actualOldOptionalDefaultIntact432
    (hard:Pr→Z→ℝ)(k:actualOldOptionalDefaultRoster432 OG)(z:Z)
    (hIntact:hard k.val z=1):
    1+actualOldOptionalDefaultValue432 OG OV hard k z=OV.profile z k.val:=by
  unfold actualOldOptionalDefaultValue432
  rw [hIntact]
  split <;> ring

/-- Zero on the original strict default plateau. The actual
Lemma 10.8 supplier proves the genuine selected profile equals
one there; no independence or new rare probability. -/
theorem actualOldOptionalDefaultPlateau432
    (hard:Pr→Z→ℝ)(k:actualOldOptionalDefaultRoster432 OG)(z:Z)
    (hp:OV.profile z k.val=1):
    actualOldOptionalDefaultValue432 OG OV hard k z=0:=by
  simp [actualOldOptionalDefaultValue432,hp]

/-- Uniform fixed value envelope before actual rare/derivative
price. True real profile values lie in [0,1]; hard in [0,1].
The optional multiplier is of modulus at most one, not a
replacement global normalized factor. -/
theorem actualOldOptionalDefaultValueBound432
    (hard:Pr→Z→ℝ)(k:actualOldOptionalDefaultRoster432 OG)(z:Z)
    (hHard:0≤hard k.val z∧hard k.val z≤1)
    (p:ℝ)(hProfile:OV.profile z k.val=(p:ℂ))(hp:0≤p∧p≤1):
    ‖actualOldOptionalDefaultValue432 OG OV hard k z‖≤1:=by
  unfold actualOldOptionalDefaultValue432
  rw [hProfile,norm_mul]
  have hdiff:‖(p:ℂ)-1‖≤1:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hp.2)]
    linarith [hp.1]
  split
  · simpa using hdiff
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hHard.1]
    exact (mul_le_mul hHard.2 hdiff (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Step17Source.Occupied.Marked
