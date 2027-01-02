import Step05ActualOriginalPrOptionalScalarReentry432
import Step05ActualFirstOriginalPhysicalPrRoster432
import Step05ActualFirstHeldMandatoryPhysicalPrValues432

/-! Full literal optional Pr dispatch, with mandatory owner
predicate from the SAME G and values from SAME V0. Haar
uses the original protected logarithm outside plateau.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualGeneratedMandatorySplit851
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {Y Seed F B C K H A0 Fr De Tag I R Z:Type*}
  [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C]
  [Fintype K][Fintype H][Fintype A0][Fintype De][Fintype Tag][DecidableEq C]
  [Fintype I][DecidableEq I][Fintype R]
variable (regular:Finset (Link (N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N F B regular
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A0)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V0:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)(A:=A0)
  (H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (w:Windows I (Link (N*2).val×Fin 3))(A:Rows (Link (N*2).val×Fin 3) R)(g:ℝ)
variable (complete:Z→I→ℝ)
variable (haarOuter:Link (N*2).val→(Fin 3→ℝ)→ℝ)
variable (Sf:Finset F)(Sn:Finset B)
variable (qEligible:NativeSite (N*2).val→Bool)
variable (eligible:Z→Pr→Bool)(hardProtector:Z→Pr→ℂ)

/-- Literal original chosen profile optional variants. V0.profile
is mandatory value; raw default and coverage multiply (value−1)
by protector outside; broad chart has no hard protector; Haar
uses the negative log of sinc² on the original safe outer support.
No evaluation of logarithm where outer profile is zero. -/
def actualFirstPhysicalPrExactOptional432 (z:Z)(p:Pr):ℂ:=by
  classical
  exact if eligible z p && decide (actualFirstOriginalPrOptionalEligible432 N regular Sf Sn qEligible p) &&
      !decide (actualOriginalPrRequired432 G p) then
    match p with
    | .inl _=>(V0.profile z p-1)*hardProtector z p
    | .inr (.inl _)=>(V0.profile z p-1)*hardProtector z p
    | .inr (.inr (.inl _))=>(V0.profile z p-1)*hardProtector z p
    | .inr (.inr (.inr (.inl _)))=>V0.profile z p-1
    | .inr (.inr (.inr (.inr e)))=>
      let h:=actualHeldBroadChartValue432 w A g haarOuter (complete z) e.1
      if h=0 then 0 else
        Complex.exp ((h*Real.log (actualHeldRegularHaarRatio432 w A g (complete z) e.1):ℝ):ℂ)-1
    else 0

/-- The literal original outer support must stay within positive
Haar chart (the larger mandatory smooth extension is separate).
The required H304 profile retains its full V0.profile. -/
theorem actualFirstPhysicalPrExactRequiredZero432(z:Z)(p:Pr)
    (hr:actualOriginalPrRequired432 G p):
    actualFirstPhysicalPrExactOptional432 regular G V0 w A g complete haarOuter Sf Sn qEligible eligible hardProtector z p=0:=by
  classical simp [actualFirstPhysicalPrExactOptional432,hr]

end Step17Source.Occupied.Marked
