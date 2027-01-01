import Step05ActualFirstHeldChronologicalWickBorel432

/-! The actual numbered post-Wick graph and closed scalar log
occurrences are in their original graph component/order. A genuine
constant incidence divisor is applied once. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851 MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old Seed K Optional:Type*}[Fintype Old][DecidableEq Old]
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

theorem actualFirstHeldPostGraphBorel432 (h:ℝ)(r:ActualPostGraphKey Graph.shape)
    (hG:actualHeldPathBorel432 Graph):
    actualHeldExteriorBorel432 (fun z=>actualPostGraphWeightedOccurrence (Graph.at z) h r):=by
  exact actualHeldExteriorSmulBorel432 _ _ (measurable_const.mul (hG r.1 r.2.1 r.2.2))
    (actualHeldExteriorConstBorel432 _)

theorem actualFirstHeldClosedScalarBorel432 (r:ActualClosedScalarKey Log.shape)
    (hS:actualHeldPathBorel432 Log):
    actualHeldExteriorBorel432 (fun z=>actualClosedScalarOccurrence (Log.at z) r):=by
  simpa only [actualClosedScalarOccurrence,Algebra.algebraMap_eq_smul_one] using
    actualHeldExteriorSmulBorel432 _ _ (hS r.1 r.1 r.2) (actualHeldExteriorConstBorel432 1)

theorem actualFirstHeldSelectedPostWickOccurrenceBorel432 (h:ℝ)(i:Key)
    (hG:actualHeldPathBorel432 Graph)(hS:actualHeldPathBorel432 Log):
    actualHeldExteriorBorel432 (fun z=>actualSelectedPostWickOccurrence
      (Graph.at z) (Log.at z) mult Bset Kset O h i):=by
  rcases i with ⟨i,hi⟩
  rcases i with (a|b)
  · exact actualHeldExteriorConstBorel432 1
  · rcases b with (b|d)
    · exact actualHeldExteriorConstBorel432 1
    · rcases d with (d|e)
      · exact actualHeldExteriorConstBorel432 1
      · rcases e with ⟨q,n⟩
        rcases q with (old|gl)
        · exact actualHeldExteriorConstBorel432 1
        · rcases gl with (g|s)
          · exact actualFirstHeldPostGraphBorel432 Graph h g hG
          · exact actualFirstHeldClosedScalarBorel432 Log s hS

theorem actualFirstHeldLocalPostWickProductBorel432 (h:ℝ)
    (hG:actualHeldPathBorel432 Graph)(hS:actualHeldPathBorel432 Log):
    actualHeldExteriorBorel432 (fun z=>actualLocalPostWickProduct
      (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h):=by
  let F:=fun i:ActualOldComponentPosition N M L cutN mult Bset Kset O read c=>fun z:Z=>
      actualSelectedPostWickOccurrence (Graph.at z) (Log.at z) mult Bset Kset O h
        (actualOldComponentKey N M L cutN mult Bset Kset O read c i)
  have hF:∀i,actualHeldExteriorBorel432 (F i):=fun i=>
    actualFirstHeldSelectedPostWickOccurrenceBorel432 Graph Log mult Bset Kset O h _ hG hS
  have hlist:=actualHeldExteriorListProdBorel432 (List.ofFn F) (by
    intro f hf
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hf
    rw [←hi]
    exact hF i)
  simpa only [actualLocalPostWickProduct,List.map_ofFn] using hlist

theorem actualFirstHeldLocalPostWickCoefficientBorel432 (h:ℝ)(W:Z→GraphExt (Slot M))
    (hW:actualHeldExteriorBorel432 W)(hG:actualHeldPathBorel432 Graph)(hS:actualHeldPathBorel432 Log):
    actualHeldExteriorBorel432 (fun z=>actualLocalPostWickCoefficient
      (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h (W z)):=by
  -- The divisor depends on the fixed key roster, not the numerical
  -- Graph/Log coefficient functions. Same actual factorial once.
  have hD:∀z,actualLocalFirstExponentDivisor (Graph.at z) (Log.at z) mult
      N M L cutN Bset Kset O read c=
      actualLocalFirstExponentDivisor Graph.shape Log.shape mult N M L cutN Bset Kset O read c:=fun _=>rfl
  intro out
  simp only [actualLocalPostWickCoefficient,hD,map_smul,smul_eq_mul]
  exact measurable_const.mul
    (actualHeldExteriorMulBorel432 _ _ (actualFirstHeldLocalPostWickProductBorel432
      Graph Log mult L cutN Bset Kset O read c h hG hS) hW out)

variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))

theorem actualFirstChronologicalHeldWBorel432
    (h:ℝ)
    (hr:∀A:Finset (Slot N),Measurable
      (fun z=>actualOutputCoefficient A (actualWholeRawCentered N (raw z))))
    (ho:actualHeldExteriorBorel432 old)
    (hc:∀C:Finset (OriginalActualThreeListArgumentMatrices948.SignedSlot (Slot N)),
      Measurable (fun z=>actualOutputCoefficient C (actualWholeComparisonSymbol (comparison z))))
    (hpp:actualHeldPathBorel432 Pplus)(hj:actualHeldPathBorel432 J)(hpc:actualHeldPathBorel432 Pc)
    (hpm:actualHeldPathBorel432 Pminus)(hp:actualHeldPathBorel432 P)
    (hm:actualHeldPathBorel432 M0)(hmc:actualHeldPathBorel432 Mc)
    (he:actualHeldPathBorel432 Ep)(hh:actualHeldPathBorel432 Eh)
    (hG:actualHeldPathBorel432 Graph)(hS:actualHeldPathBorel432 Log):
    actualHeldExteriorBorel432 (actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c
      raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh h):=
  actualFirstHeldLocalPostWickCoefficientBorel432 Graph Log mult L cutN Bset Kset O read c h _
    (actualFirstCompleteWeightedPhysicalPathPrimitiveBorel432 raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh h hr ho hc hpp hj hpc hpm hp hm hmc he hh) hG hS


end
end Step17Source.Occupied.Marked
