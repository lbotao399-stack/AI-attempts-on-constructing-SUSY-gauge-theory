import GroupedPaths.PathMatrices

/-! Stacking preserves the disjoint physical coordinates. Transposition and adjunction have different signed readings and the same unsigned cost. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ}

def Paths.transpose (A : Paths Ω α m n) : Paths Ω α n m := ⟨fun j i => A.get i j⟩
def Paths.adjoint (A : Paths Ω α m n) : Paths Ω α n m := ⟨fun j i => (A.get i j).conjugate⟩

theorem Paths.transpose_read (A : Paths Ω α m n) (x : Ω) :
    A.transpose.read x = (A.read x)ᵀ := rfl

theorem Paths.transpose_price (A : Paths Ω α m n) :
    A.transpose.price = A.priceᵀ := rfl

theorem Paths.adjoint_read (A : Paths Ω α m n) (x : Ω) :
    A.adjoint.read x = (A.read x).conjTranspose :=
  Matrix.ext (fun _ _ => Entry.conjugate_read _ x)

theorem Paths.adjoint_price (A : Paths Ω α m n) :
    A.adjoint.price = A.priceᵀ := rfl

def Paths.cols (A : Paths Ω α l m) (B : Paths Ω α l n) : Paths Ω α l (m ⊕ n) :=
  ⟨fun i => Sum.elim (A.get i) (B.get i)⟩

def Paths.rows (A : Paths Ω α m l) (B : Paths Ω α n l) : Paths Ω α (m ⊕ n) l :=
  (A.transpose.cols B.transpose).transpose

theorem Paths.cols_read (A : Paths Ω α l m) (B : Paths Ω α l n) (x : Ω) :
    (A.cols B).read x = Matrix.fromCols (A.read x) (B.read x) := by
  ext i j
  cases j <;> rfl

theorem Paths.cols_price (A : Paths Ω α l m) (B : Paths Ω α l n) :
    (A.cols B).price = Matrix.fromCols A.price B.price := by
  ext i j
  cases j <;> rfl

theorem Paths.rows_read (A : Paths Ω α m l) (B : Paths Ω α n l) (x : Ω) :
    (A.rows B).read x = Matrix.fromRows (A.read x) (B.read x) := by
  ext i j
  cases i <;> rfl

theorem Paths.rows_price (A : Paths Ω α m l) (B : Paths Ω α n l) :
    (A.rows B).price = Matrix.fromRows A.price B.price := by
  ext i j
  cases i <;> rfl

def Paths.zero : Paths Ω α m n := ⟨fun _ _ => Entry.empty Ω α⟩
def Paths.unit [DecidableEq n] : Paths Ω α n n :=
  ⟨fun i j => if i = j then Entry.constant Ω α 1 else Entry.empty Ω α⟩

theorem Paths.zero_read (x : Ω) : (Paths.zero : Paths Ω α m n).read x = 0 :=
  Matrix.ext (fun _ _ => Entry.empty_read _)

theorem Paths.zero_price : (Paths.zero : Paths Ω α m n).price = 0 :=
  Matrix.ext (fun _ _ => Entry.empty_total)

theorem Paths.unit_read [DecidableEq n] (x : Ω) :
    (Paths.unit : Paths Ω α n n).read x = 1 := by
  ext i j
  by_cases e : i = j <;> simp [Paths.unit, Paths.read, e, Entry.constant_read,
    Entry.empty_read, Matrix.one_apply]

theorem Paths.unit_price [DecidableEq n] : (Paths.unit : Paths Ω α n n).price = 1 := by
  ext i j
  by_cases e : i = j <;> simp [Paths.unit, Paths.price, e, Entry.constant_total,
    Entry.empty_total, Matrix.one_apply]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.transpose
#print axioms XuGap.GroupedPaths.Paths.adjoint
#print axioms XuGap.GroupedPaths.Paths.transpose_read
#print axioms XuGap.GroupedPaths.Paths.transpose_price
#print axioms XuGap.GroupedPaths.Paths.adjoint_read
#print axioms XuGap.GroupedPaths.Paths.adjoint_price
#print axioms XuGap.GroupedPaths.Paths.cols
#print axioms XuGap.GroupedPaths.Paths.rows
#print axioms XuGap.GroupedPaths.Paths.cols_read
#print axioms XuGap.GroupedPaths.Paths.cols_price
#print axioms XuGap.GroupedPaths.Paths.rows_read
#print axioms XuGap.GroupedPaths.Paths.rows_price
#print axioms XuGap.GroupedPaths.Paths.zero
#print axioms XuGap.GroupedPaths.Paths.unit
#print axioms XuGap.GroupedPaths.Paths.zero_read
#print axioms XuGap.GroupedPaths.Paths.zero_price
#print axioms XuGap.GroupedPaths.Paths.unit_read
#print axioms XuGap.GroupedPaths.Paths.unit_price
