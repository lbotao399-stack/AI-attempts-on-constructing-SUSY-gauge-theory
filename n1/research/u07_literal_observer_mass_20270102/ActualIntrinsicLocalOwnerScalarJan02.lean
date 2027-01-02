import ActualIntrinsicLocalAssignedNumericJan02
import ActualOldReverseLocalOwnerScalarWeight432

/-! Direct original one-Gaussian scalar numerator on the
actual intrinsic typed canonical chart: owner keys (not
all outside mandatory owners), exact disjoint ratio and
nonratio optional ticket rosters, and one actual rare
prefix factor. These are the original original local fields,
no new positive law or global witness. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851
open Step17Source.Occupied.HardTwo
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι Optional:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι][DecidableEq Optional]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (opt:Finset Optional)(ratioKey:γ↪Optional)
variable (hRatio:∀g,ratioKey g∈opt)

/-- Literal ratio image deletion, not a new optional roster.
The actual local physical ticket provides all three
classes and chooses each ratio label once. -/
def actualIntrinsicNonRatioJan02:Finset Optional:=
  opt \ (Finset.univ.image ratioKey)

def actualIntrinsicLocalBaseJan02(v:Optional→(ι→ℝ)→ℂ)(rare:(ι→ℝ)→ℂ)(z:ι→ℝ):ℂ:=
  (∏q∈actualIntrinsicNonRatioJan02 opt ratioKey,v q z)*rare z

theorem actualIntrinsicOptionalSplitJan02(v:Optional→(ι→ℝ)→ℂ)(z:ι→ℝ):
    (∏q∈opt,v q z)=
      (∏g:γ,v (ratioKey g) z)*(∏q∈actualIntrinsicNonRatioJan02 opt ratioKey,v q z):=by
  classical
  have hs:Finset.univ.image ratioKey⊆opt:=by
    rintro q hq
    obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp hq
    exact hRatio g
  have hm:(∏q∈Finset.univ.image ratioKey,v q z)=(∏g:γ,v (ratioKey g) z):=by
    rw [Finset.prod_image]
    exact fun _ _ _ _ h=>ratioKey.injective h
  unfold actualIntrinsicNonRatioJan02
  rw [←hm,mul_comm]
  exact (Finset.prod_sdiff hs).symm

/-- Actual existing owner scalar with local physical ratio
values, separate actual nonratio and rare fields and actual
assigned coefficient. Each scalar factor is present once.
The local key/branch decoder supplies v, rare and exact
ratio endpoints on the canonical real Used; no need
to rebuild a global component just to evaluate this product. -/
def actualIntrinsicLocalWeightedJan02
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(v:Optional→(ι→ℝ)→ℂ)
    (rare score:(ι→ℝ)→ℂ)(z:ι→ℝ):ℂ:=
  score z*actualOldReverseLocalOwnerScalarWeight432 G V owners β
    ratio (actualIntrinsicLocalBaseJan02 opt ratioKey v rare) (fun _=>1) z

theorem actualIntrinsicLocalWeightedProductJan02
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(v:Optional→(ι→ℝ)→ℂ)
    (rare score:(ι→ℝ)→ℂ)(z:ι→ℝ):
    actualIntrinsicLocalWeightedJan02 G V owners opt ratioKey β ratio v rare score z=
      (∏owner∈owners,actualOldReverseSelectedOwnerFactor432 G V β owner z)*
      (∏g,ratio g z)*(∏q∈actualIntrinsicNonRatioJan02 opt ratioKey,v q z)*rare z*score z:=by
  unfold actualIntrinsicLocalWeightedJan02 actualOldReverseLocalOwnerScalarWeight432
    actualIntrinsicLocalBaseJan02
  ring

end
end XuGap.ActualGeneratedComponentIntegrated851
