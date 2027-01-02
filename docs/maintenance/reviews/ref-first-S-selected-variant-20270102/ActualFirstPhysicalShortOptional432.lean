import ActualFirstTopDetPhysicalSelectedRole432
import Step05ActualFirstRegularEnergySelectedScalarReentry432

/-! Original short physical optional exponent at actual
physical C/energy/localPair keys on original protected
common analytic support. No grade/key duplication and no
raw extrapolation beyond outer support. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped Classical BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {Seed H Z:Type}[Fintype Seed][Fintype H]
variable (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))
variable (row:ActualOrdinaryRowConstants)(topMID:ActualFlagshipWilsonTopFamily432)
variable (U:Z→Paper.GaugeField (N*2))(β:ℂ)
variable (eligible:Z→ActualFirstTopDetScalarKey432 N→Bool)
variable (outer:Z→ActualFirstTopDetScalarKey432 N→ℝ)
variable (requiredLocal:FineLink N→Bool)

/-- The protected short C actual physical record values,
already H-transformed once, one outer profile INSIDE the
exponent. At nonzero actual outer all original analytic
good-domain/guard conditions supplied by same source.
No evaluation at outer zero. Long tails remain raw. -/
def actualFirstTopDetShortOptional432(z:Z)(k:ActualFirstTopDetScalarKey432 N):ℂ:=
  let h:=outer z k
  if eligible z k && decide (h≠0) then
    match k with
    | .inl p=>actualFirstHardFineTopC3ShortMayer432 N
      (actualFirstHardFinePhysicalC3Bank432 N row topMID cutN p) (U z) β h
    | .inr (.inl p)=>actualFirstHardFineTopC4ShortMayer432 N
      (actualFirstHardFinePhysicalC4Bank432 N row topMID cutN p) (U z) β h
    | .inr (.inr (.localPair e))=>
      if requiredLocal e then 0 else
        Complex.exp (-(h:ℂ)*(actualFirstHeldDeterminantValue432 N M L D z (.localPair e):ℂ))-1
    | .inr (.inr (.windowTail ..))=>0
    | .inr (.inr (.covarianceTail ..))=>0
  else 0

section Energy
open XuGap.NativeSchwartz XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualEnergyOccurrence851
variable {Y Seed0 F B C K H0 Fr De Tag Pr Z0:Type*}
  [PseudoMetricSpace Y][Fintype Y][Fintype Seed0][Fintype F][Fintype B][Fintype C]
  [Fintype K][Fintype H0][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed0)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=H0)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z0)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=H0)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (sf:H0→F→Bool)(sb:H0→B→Bool)(β0:ℂ)
variable (eligible0:Z0→ActualFirstRegularEnergyKey432 H0 F B C K→Bool)
variable (outer0:Z0→ActualFirstRegularEnergyKey432 H0 F B C K→ℝ)

/-- Full actual grouped raw/current value and separate actual
positive mean key. Same actual G,V, required H200 excluded;
outer multiplies one exponent, never separate short Taylor
Mayer terms. At coupling grade parameter one, original
graded sum recovers this exact actual protected value. -/
def actualFirstEnergyShortOptional432(z:Z0)(k:ActualFirstRegularEnergyKey432 H0 F B C K):ℂ:=
  let q:=outer0 z k
  if eligible0 z k && !decide (actualFirstRegularEnergyRequired432 G k) && decide (q≠0)
  then actualFirstOptionalExponentMayer432 (β0*(q:ℂ)*(actualFirstRegularEnergyValue432 G V sf sb z k:ℂ))
  else 0

end Energy
end Step17Source.Occupied.Marked
