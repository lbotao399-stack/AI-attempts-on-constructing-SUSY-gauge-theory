import GroupedPaths.BlockCosts

/-! The creation and removal maps of the original ordered raw, inherited and comparison lists. The complement has its own grouped path source. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f] [DecidableEq f]

def creation (Pplus J Pc : Paths Ω α f f) : Paths Ω α f (ActualSlots f) :=
  (Pplus.mul J).transpose.cols ((Pc.cols Paths.zero).cols (Paths.unit.cols Paths.zero))

def removal (Pminus P : Paths Ω α f f) : Paths Ω α (ActualSlots f) f :=
  Pminus.rows ((Paths.zero.rows P.adjoint).rows (Paths.zero.rows Paths.unit))

theorem creation_read (Pplus J P Pc : Paths Ω α f f) (ha : 0 ≤ α) (x : Ω)
    (comp : Pc.read x = 1 - P.read x) :
    (creation Pplus J Pc).read x = actualCreation (Pplus.read x) (J.read x) (P.read x) := by
  simp only [creation, Paths.cols_read, Paths.transpose_read, Paths.mul_read _ _ ha,
    Paths.unit_read, Paths.zero_read, comp, actualCreation, rawCreation, inheritedCreation,
    comparisonCreation]

omit [Fintype f] in
theorem removal_read (Pminus P : Paths Ω α f f) (x : Ω) :
    (removal Pminus P).read x = actualRemoval (Pminus.read x) (P.read x) := by
  simp only [removal, Paths.rows_read, Paths.adjoint_read, Paths.unit_read, Paths.zero_read,
    actualRemoval, rawRemoval, inheritedRemoval, comparisonRemoval]

def openPaths (Pplus J Pc Pminus P : Paths Ω α f f)
    (Ep : Paths Ω α c f) (Eh : Paths Ω α f c) : Paths Ω α (ActualSlots f) (SignedSlot c) :=
  (Ep.mul (creation Pplus J Pc)).transpose.cols ((removal Pminus P).mul Eh)

theorem open_read (Pplus J Pc Pminus P : Paths Ω α f f)
    (Ep : Paths Ω α c f) (Eh : Paths Ω α f c)
    (ha : 0 ≤ α) (x : Ω) (comp : Pc.read x = 1 - P.read x) :
    (openPaths Pplus J Pc Pminus P Ep Eh).read x =
    Matrix.fromCols ((Ep.read x * actualCreation (Pplus.read x) (J.read x) (P.read x))ᵀ)
      (actualRemoval (Pminus.read x) (P.read x) * Eh.read x) := by
  simp only [openPaths, Paths.cols_read, Paths.transpose_read, Paths.mul_read _ _ ha,
    creation_read _ _ _ _ ha x comp, removal_read]

variable {n : Type}

def ordered (Y : Paths Ω α n f) (M Mc : Paths Ω α f f) (X : Paths Ω α f n) :
    Paths Ω α n n := ((Y.mul M).mul X).transpose.add ((Y.mul Mc).mul X)

theorem ordered_read (Y : Paths Ω α n f) (M Mc : Paths Ω α f f) (X : Paths Ω α f n)
    (ha : 0 ≤ α) (x : Ω) (comp : Mc.read x = 1 - M.read x) :
    (ordered Y M Mc X).read x = orderedContract (M.read x) (X.read x) (Y.read x) := by
  simp only [ordered, Paths.add_read _ _ ha, Paths.transpose_read, Paths.mul_read _ _ ha,
    orderedContract, comp]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.creation
#print axioms XuGap.GroupedPaths.removal
#print axioms XuGap.GroupedPaths.creation_read
#print axioms XuGap.GroupedPaths.removal_read
#print axioms XuGap.GroupedPaths.openPaths
#print axioms XuGap.GroupedPaths.open_read
#print axioms XuGap.GroupedPaths.ordered
#print axioms XuGap.GroupedPaths.ordered_read
