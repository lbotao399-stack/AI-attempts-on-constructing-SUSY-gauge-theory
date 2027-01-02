import ActualFirstLikelihoodBeforeDefaults432
import Step05ActualFirstOriginalPhysicalPrRoster432
import Step05ActualFirstPrPhysicalPlateauZero432

/-! Actual intact fine Pr partition -> complete protected
predictor patch weak -> H1-only reverse likelihood. The
two physical patch receipts are specified on actual
complete raw query faces, not an arbitrary min condition.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualChosenSeedSector851
open XuGap.NativeSchwartz XuGap.ActualGeneratedComponentIntegrated851
open scoped Classical BigOperators
variable {N:ℕ+}
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {Y Seed F B C K A H Fr De Tag Z:Type*}
  [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C]
  [Fintype K][Fintype A][Fintype H][Fintype De][Fintype Tag][DecidableEq C]
  [DecidableEq F][DecidableEq B]
variable (regular:Finset (Link (N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N F B regular
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)(A:=A)
  (H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (Sf:Finset F)(t δ:ℝ)(χ:ℝ→ℝ)(rawChord:Z→F→ℝ)

/-- Exactly the original intact fine partition, before the
optional default expansion. No H300-only subset. -/
def actualFirstIntactFineProduct432(z:Z):ℂ:=
  ∏p:F,V.profile z (.inl p)

theorem actualFirstIntactFineFactorNonzero432(z:Z)(p:F)
    (h:actualFirstIntactFineProduct432 regular V z≠0):
    V.profile z (.inl p)≠0:=by
  classical
  intro hz
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ p) hz

/-- If a true DEFAULT face profile is nonzero, its literal
physical raw chord is below twice the original δt threshold. -/
theorem actualFirstIntactRawChord432(z:Z)(p:F)
    (hIntact:actualFirstIntactFineProduct432 regular V z≠0)(hDefault:p∉Sf)
    (hδt:0<δ*t)(hChord:0≤rawChord z p)
    (hχ:∀s,4≤s→χ s=0)
    (hVal:V.profile z (.inl p)=(smallProfile χ (δ*t) (rawChord z p):ℂ)):
    rawChord z p<2*(δ*t):=by
  by_contra hn
  have hratio:2≤rawChord z p/(δ*t):=(le_div_iff₀ hδt).2 (le_of_not_gt hn)
  have hsq:4≤(rawChord z p/(δ*t))^2:=by nlinarith
  have hz:smallProfile χ (δ*t) (rawChord z p)=0:=by
    unfold smallProfile
    exact hχ _ hsq
  exact actualFirstIntactFineFactorNonzero432 regular V z p hIntact (by rw [hVal,hz];simp)

/-- Both fixed physical patch receipts are literal original:
outside H1 every complete raw proof-fill/test face is a
default, and weak complete faces force the actual minimizing
frame/connector branch for every selected tag. -/
theorem actualFirstIntactPrSuppressLikelihood432
    (patch:Tag→Finset F)(z:Z)(hδt:0<δ*t)
    (hChord:∀p,0≤rawChord z p)(hχ:∀s,4≤s→χ s=0)
    (hVal:∀p,p∉Sf→V.profile z (.inl p)=(smallProfile χ (δ*t) (rawChord z p):ℂ))
    (hOutside:∀k,¬actualFirstLikelihoodRequired432 G k→Disjoint Sf (patch k))
    (hActualMin:∀k,(∀p∈patch k,rawChord z p<2*(δ*t))→V.likelihood z k=1):
    actualFirstIntactFineProduct432 regular V z*(∏k:Tag,V.likelihood z k)=
      actualFirstIntactFineProduct432 regular V z*(∏k:Tag,actualFirstLikelihoodRetained432 G V z k):=by
  apply actualFirstLikelihoodIntactReplacement432 G V z (actualFirstIntactFineProduct432 regular V z)
  intro hn k hk
  apply hActualMin k
  intro p hp
  have hs:p∉Sf:=fun h=>(Finset.disjoint_left.mp (hOutside k hk)) h hp
  exact actualFirstIntactRawChord432 regular V Sf t δ χ rawChord z p hn hs hδt (hChord p) hχ (hVal p hs)

end Step17Source.Occupied.Marked
