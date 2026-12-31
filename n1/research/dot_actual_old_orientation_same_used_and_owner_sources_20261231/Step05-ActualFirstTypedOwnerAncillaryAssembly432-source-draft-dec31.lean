import Step05ActualFirstGeneratedSeedIncidentCard432
import Step05ActualFirstAncillaryPhysicalAnchor432
import ActualOwnerWindowDiagonalBand432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Original first typed owner: exact frozen/paired link-log/tag
count fields of actualGeneratedOwnerNumerics. Real Pr Haar factor
bounded independently of optional log/Mayer roles. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {F B C K Flag H:Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
  [DecidableEq B][DecidableEq Flag][Fintype H][Fintype Flag]
variable (cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (h0:H)(flag:Flag→NativeSite M.val)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
variable (r:ℝ)
local notation "SITES" => firstGeneratedSeedSites N M L cutFine cutN X h0 flag Sf Sn Bad
variable (o:originalFullSeedComponent851 SITES r)

def actualFirstOwnerFineCountCost432 (b:ℕ):ℕ:=4*(2*b+1)^4*((2*L)^4*4)
def actualFirstOwnerTagCountCost432 (b:ℕ):ℕ:=4*(2*b+1)^4*6

theorem actualFirstTypedAncillaryCountFields432 (hL:0<L)(hNM:N.val=L*M.val)
    (hr:1≤r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (frozen:Finset (Paper.Lattice(N*2)×Fin 4)):
    ((generatedFrozenRows SITES r o frozen
      (fun e=>compoundNativeParent N M L cutN e.1)).card:ℝ)≤
      (actualFirstOwnerFineCountCost432 L b:ℝ)*(nativeOwnerCount SITES r o:ℝ) ∧
    ((generatedDetRows SITES r o (actualFirstDetAnchors432 N M L cutN)).card:ℝ)≤
      (actualFirstOwnerFineCountCost432 L b:ℝ)*(nativeOwnerCount SITES r o:ℝ) ∧
    ((generatedLikelihoodRows SITES r o (actualFirstTagAnchors432 M)).card:ℝ)≤
      (actualFirstOwnerTagCountCost432 b:ℝ)*(nativeOwnerCount SITES r o:ℝ):=by
  classical
  have hi:∀s,(SITES s).card≤4:=
    actualFirstGeneratedSeedSitesCard432 N M L cutFine cutN X h0 flag Sf Sn Bad
  have h1:=actualFirstGeneratedFrozenCount432 N M L cutN SITES r o hL hNM b hb hi frozen
  have h2:=actualFirstGeneratedDetCount432 N M L cutN SITES r o hL hNM
    (by linarith:0≤r) b hb hi (actualFirstDetAnchors432 N M L cutN)
    (actualFirstDetAnchorRep432 N M L cutN hNM r hr)
  have h3:=actualFirstGeneratedTagCount432 M SITES r o (by linarith:0≤r)
    b hb hi (actualFirstTagAnchors432 M) (actualFirstTagAnchorRep432 M r hr)
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3

/-- The literal original real Haar ratio on exponential coordinates.
This is not its logarithm and not the optional Mayer complement. -/
def actualFirstRealHaarRatio432 (a:ℝ):ℝ:=
  if a=0 then 1 else (Real.sin a/a)^2

theorem actualFirstRealHaarRatioCap432 (a:ℝ):
    0≤actualFirstRealHaarRatio432 a ∧ actualFirstRealHaarRatio432 a≤1:=by
  unfold actualFirstRealHaarRatio432
  split_ifs with h
  · norm_num
  · refine ⟨sq_nonneg _,?_⟩
    have hs:|Real.sin a|≤|a|:=Real.abs_sin_le_abs _
    have ha:0<|a|:=abs_pos.mpr h
    have hh:|Real.sin a/a|≤1:=by
      rw [abs_div]
      exact (div_le_iff₀ ha).mpr (by simpa using hs)
    nlinarith [abs_nonneg (Real.sin a/a),sq_abs (Real.sin a/a),
      mul_nonneg (sub_nonneg.mpr hh) (abs_nonneg (Real.sin a/a))]

theorem actualFirstRealHaarRatioNormCap432 (a:ℝ):
    ‖(actualFirstRealHaarRatio432 a:ℂ)‖≤1:=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actualFirstRealHaarRatioCap432 a).1]
  exact (actualFirstRealHaarRatioCap432 a).2

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstTypedAncillaryCountFields432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRealHaarRatioNormCap432
