import ActualOldActualWickTotalParity432
import ActualChronologicalSelectedPostWickPaths432

/-! The actual selected original post-Wick graph copy is
bilinear and the closed scalar root has degree zero.
Thus their exact selected ordered product is even, not a
new arbitrary parity premise. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualExteriorCoefficientRead851 OriginalActualCompletePathMatrix948
noncomputable section
open scoped BigOperators
variable {G:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:PathMatrix G G)

theorem actualOldPostGraphOccurrenceParity432(h:ℝ)(p:ActualPostGraphKey D):
    actualOldExteriorParity432 0 (actualPostGraphWeightedOccurrence D h p):=by
  unfold actualPostGraphWeightedOccurrence
  have h:=actualOldActualOpenWordParity432 (signedBasis (EndLabel G))
    ([.inl p.1,.inr p.2.1]:List (EndLabel G))
  intro A hn
  have he:=actualOldExteriorParitySmul432 2 _ _ h A hn
  simpa using he

theorem actualOldClosedScalarOccurrenceParity432(p:ActualClosedScalarKey SLog):
    actualOldExteriorParity432 0 (actualClosedScalarOccurrence SLog p):=by
  unfold actualClosedScalarOccurrence
  rw [Algebra.algebraMap_eq_smul_one]
  exact actualOldExteriorParitySmul432 0 _ _ actualOldExteriorOneParity432

theorem actualOldSelectedEvenProduct432
    (L:List (GraphExt G))(hL:∀F∈L,actualOldExteriorParity432 0 F):
    actualOldExteriorParity432 0 L.prod:=by
  induction L with
  | nil=>exact actualOldExteriorOneParity432
  | cons F fs ih=>
    simp only [List.prod_cons]
    exact actualOldExteriorParityMul432 0 0 _ _ (hL F (by simp))
      (ih (fun r hr=>hL r (by simp [hr])))

variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
theorem actualOldSelectedPostWickOccurrenceParity432(h:ℝ)(i:Key):
    actualOldExteriorParity432 0 (actualSelectedPostWickOccurrence D SLog mult Bset Kset O h i):=by
  unfold actualSelectedPostWickOccurrence
  split <;> first | exact actualOldPostGraphOccurrenceParity432 D _ _
    | exact actualOldClosedScalarOccurrenceParity432 SLog _
    | exact actualOldExteriorOneParity432

theorem actualOldLocalPostWickProductParity432(h:ℝ):
    actualOldExteriorParity432 0 (actualLocalPostWickProduct D SLog mult N M L cutN Bset Kset O read c h):=by
  unfold actualLocalPostWickProduct
  apply actualOldSelectedEvenProduct432
  intro F hF
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hF
  exact actualOldSelectedPostWickOccurrenceParity432 D SLog mult N M L cutN Bset Kset O read c h _

end
end Step17Source.Occupied.Marked
