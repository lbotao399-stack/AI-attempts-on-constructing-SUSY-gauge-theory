import Step05ActualFirstMarkedRolePrice432
import ActualFirstHeldOldSelectedFactor432

/-! Direct actual pointwise selected marked role-price receiver.
Inputs are the separate numeric source caps from the actual
selected role list. The conclusion is precisely the original
chronological hCost, not an arbitrary supplied hCost premise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Matrix
variable {Z:Type}{N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old Seed K S Rat:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq S][DecidableEq Rat]
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log.shape):=by
  letI:∀i:Slot M,Fintype (Log.shape.Path i i):=fun i=>Log.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Log.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset (S⊕Rat))
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (Q:ActualOldOrderedComponentKeys432 Graph.shape Log.shape mult Bset Kset O N M L cutN read c)
variable (E:Z→(Σe:Old,Fin(mult (.inl e)))→ℂ)(Sval:Z→S→ℂ)(Kval:Z→K→InheritedPhysicalExt N)
variable (raw:Z→Paper.Grassmann N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
local notation "α" => actualFirstOldFactorAlpha432 Graph Log mult L cutN Bset Kset O read c Q E Sval
local notation "Klist" => actualFirstOldFactorKlist432 Graph Log mult L cutN Bset Kset O read c Q Kval
local notation "old" => actualFirstOldFactorWhole432 Graph Log mult L cutN Bset Kset O read c Q E Sval Kval

/-- Each factor of B0 corresponds to literal selected role
(the exact first local exponent divisor unchanged).
PW is actual shared-Z raw, mark and derivative polynomial. -/
theorem actualFirstSelectedRoleHCost432 (h s b:ℝ)(z:Z)
    (hh:0<h)(hb:0<b)(hs:0≤s)(hr:s+2*(Real.sqrt b/h)≤1)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z))
    (BD BS BK BC BR PW:ℝ)
    (hBD:0≤BD)(hBS:0≤BS)(hBK:0≤BK)(hBC:0≤BC)(hBR:0≤BR)(hPW:0≤PW)
    (hPost:actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h≤BD)
    (hAlpha:‖α z‖≤BS)
    (hK:((Klist z).map (actualInputExteriorRadius h)).prod≤BK)
    (hComp:let ρ:=h*(s+2*(Real.sqrt b/h))
      (((comparison z).map fun reg=>(reg.map (actualComparisonRawTermPrice432
        (ρ+1/(2*ρ)))).sum).prod)≤BC)
    (hRaw:actualInputExteriorRadius (h*(s+2*(Real.sqrt b/h)))
      (actualWholeRawCentered N (raw z))≤BR*PW):
    actualChronologicalHeldWPrice Graph Log mult L cutN Bset Kset O read c raw old comparison h s b z≤
      (‖actualLocalFirstExponentDivisor (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c‖*
        BD*BS*BK*BC*BR)*PW:=by
  have hρ:0<h*(s+2*(Real.sqrt b/h)):=mul_pos hh
    (add_pos_of_nonneg_of_pos hs (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.2 hb) hh)))
  have hold:=actualFirstOldFactorWhole_eq432 Graph Log mult L cutN Bset Kset O read c Q E Sval Kval z
  apply (actualFirstMarkedRolePrice_bound432 Graph Log mult L cutN Bset Kset O read c
    raw old comparison h s b (α z) (Klist z) z hh hb hs hr hold wD wS).trans
  let ρ:=h*(s+2*(Real.sqrt b/h))
  have hK0:0≤((Klist z).map (actualInputExteriorRadius h)).prod:=by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
    exact actualInputExteriorRadius_nonneg432 h hh.le v
  have hR0:=actualInputExteriorRadius_nonneg432 ρ hρ.le (actualWholeRawCentered N (raw z))
  have hPost0:0≤actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h:=
    (actualExteriorL1_nonneg _).trans (actualLocalPostWickProduct_bound
      (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h wD wS)
  have hComp0:0≤(((comparison z).map fun reg=>(reg.map (actualComparisonRawTermPrice432
        (ρ+1/(2*ρ)))).sum).prod):=
    (actualInputExteriorRadius_nonneg432 ρ hρ.le (actualWholeComparisonSymbol (comparison z))).trans
      (actualComparisonWholeRegionRadius432 ρ hρ (comparison z))
  unfold actualFirstMarkedRolePrice432
  dsimp only
  have hm:=mul_le_mul
    (mul_le_mul hRaw (mul_le_mul hAlpha hK hK0 (norm_nonneg _)) (mul_nonneg (norm_nonneg _) hK0)
      (mul_nonneg hBR hPW))
    hComp hComp0 (mul_nonneg (mul_nonneg hBR hPW) (mul_nonneg hBS hBK))
  have hf:=mul_le_mul hPost hm
    (mul_nonneg (mul_nonneg hR0 (mul_nonneg (norm_nonneg _) hK0)) hComp0) hBD
  convert mul_le_mul_of_nonneg_left hf (norm_nonneg
    (actualLocalFirstExponentDivisor (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c)) using 1 <;> ring

end Step17Source.Occupied.Marked
