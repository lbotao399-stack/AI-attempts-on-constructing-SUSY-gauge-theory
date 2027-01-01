import Step05ActualFirstInputRadiusMonotone432
import ActualChronologicalFirstRolePrice432

/-! Actual marked (nonempty raw) version of existing first role
price; uses literal physical whole raw centered symbol once.
Arbitrary incoming K uses contracted radius, original h retained.
No score, no actual per-role numerical supplier inferred. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Matrix

variable {Z:Type}{N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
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
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))

def actualFirstMarkedRolePrice432 (h s b:ℝ)(α:ℂ)
    (Klist:List (InheritedPhysicalExt N))(z:Z):ℝ:=
  let ρ:=h*(s+2*(Real.sqrt b/h))
  ‖actualLocalFirstExponentDivisor (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c‖*
    actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h*
      (actualInputExteriorRadius ρ (actualWholeRawCentered N (raw z))*
       (‖α‖*(Klist.map (actualInputExteriorRadius h)).prod)*
       (((comparison z).map fun reg=>(reg.map (actualComparisonRawTermPrice432
         (ρ+1/(2*ρ)))).sum).prod))

theorem actualFirstMarkedRolePrice_bound432
    (h s b:ℝ)(α:ℂ)(Klist:List (InheritedPhysicalExt N))(z:Z)
    (hh:0<h)(hb:0<b)(hs:0≤s)(hr:s+2*(Real.sqrt b/h)≤1)
    (hold:old z=α • Klist.prod)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z)):
    actualChronologicalHeldWPrice Graph Log mult L cutN Bset Kset O read c
      raw old comparison h s b z≤
      actualFirstMarkedRolePrice432 Graph Log mult L cutN Bset Kset O read c
        raw comparison h s b α Klist z:=by
  let ρ:=h*(s+2*(Real.sqrt b/h))
  have hρ:0<ρ:=mul_pos hh (add_pos_of_nonneg_of_pos hs
    (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.2 hb) hh)))
  have hp:0≤actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h:=
    (actualExteriorL1_nonneg _).trans (actualLocalPostWickProduct_bound
      (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h wD wS)
  have hK:=actualFirstOldFactorContractedRadius432 h s b hh hs hb.le hr α (old z) Klist hold
  have hC:=actualComparisonWholeRegionRadius432 ρ hρ (comparison z)
  have hR0:=actualInputExteriorRadius_nonneg432 ρ hρ.le (actualWholeRawCentered N (raw z))
  have hK0:=actualInputExteriorRadius_nonneg432 ρ hρ.le (old z)
  have hC0:=actualInputExteriorRadius_nonneg432 ρ hρ.le (actualWholeComparisonSymbol (comparison z))
  unfold actualChronologicalHeldWPrice actualFirstMarkedRolePrice432
  change ‖actualLocalFirstExponentDivisor (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c‖*
    actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h*
      (actualInputExteriorRadius ρ (actualWholeRawCentered N (raw z))*
       actualInputExteriorRadius ρ (old z)*actualInputExteriorRadius ρ
       (actualWholeComparisonSymbol (comparison z)))≤_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hK hR0) hC hC0
      (mul_nonneg hR0 (hK0.trans hK))) (mul_nonneg (norm_nonneg _) hp)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstMarkedRolePrice_bound432
