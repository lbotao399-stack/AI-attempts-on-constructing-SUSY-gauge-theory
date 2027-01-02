import GroupedPaths.ElementaryPath
import OriginalActualThreeListOpenPairPaths851

/-! Rectangular matrices of complete series. The intermediate coordinates are the physical matrix coordinates. Every occurrence pair survives as a separate label. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ}

structure Paths (Ω : Type) (α : ℝ) (m n : Type) where
  get : m → n → Entry Ω α

def Paths.read (A : Paths Ω α m n) (x : Ω) : Matrix m n ℂ :=
  fun i j => (A.get i j).read x

def Paths.price (A : Paths Ω α m n) : Matrix m n ℝ :=
  fun i j => (A.get i j).total

theorem Paths.nonneg (A : Paths Ω α m n) (i : m) (j : n) : 0 ≤ A.price i j :=
  (A.get i j).total_nn

theorem Paths.dominated (A : Paths Ω α m n) (ha : 0 ≤ α) (x : Ω) (i : m) (j : n) :
    ‖A.read x i j‖ ≤ A.price i j := (A.get i j).read_le ha x

def Paths.mul [Fintype m] (A : Paths Ω α l m) (B : Paths Ω α m n) : Paths Ω α l n :=
  ⟨fun i j => Entry.collect (fun k => (A.get i k).concat (B.get k j))
    (hasSum_fintype _).summable⟩

theorem Paths.mul_read [Fintype m] (A : Paths Ω α l m) (B : Paths Ω α m n)
    (ha : 0 ≤ α) (x : Ω) : (A.mul B).read x = A.read x * B.read x := by
  ext i j
  simp only [Paths.mul, Paths.read, Entry.collect_read _ _ ha, tsum_fintype,
    Entry.concat_read _ _ ha, Matrix.mul_apply]

theorem Paths.mul_price [Fintype m] (A : Paths Ω α l m) (B : Paths Ω α m n) :
    (A.mul B).price = A.price * B.price := by
  ext i j
  simp only [Paths.mul, Paths.price, Entry.collect_total, tsum_fintype, Entry.concat_total,
    Matrix.mul_apply]

def Paths.add (A B : Paths Ω α m n) : Paths Ω α m n :=
  ⟨fun i j => (A.get i j).combine (B.get i j)⟩

theorem Paths.add_read (A B : Paths Ω α m n) (ha : 0 ≤ α) (x : Ω) :
    (A.add B).read x = A.read x + B.read x :=
  Matrix.ext (fun i j => (A.get i j).combine_read (B.get i j) ha x)

theorem Paths.add_price (A B : Paths Ω α m n) :
    (A.add B).price = A.price + B.price :=
  Matrix.ext (fun i j => (A.get i j).combine_total (B.get i j))

def Paths.scale (A : Paths Ω α m n) (z : ℂ) : Paths Ω α m n :=
  ⟨fun i j => (Entry.constant Ω α z).concat (A.get i j)⟩

theorem Paths.scale_read (A : Paths Ω α m n) (z : ℂ) (ha : 0 ≤ α) (x : Ω) :
    (A.scale z).read x = z • A.read x := by
  ext i j
  simp only [Paths.scale, Paths.read, Entry.concat_read _ _ ha, Entry.constant_read,
    Matrix.smul_apply, smul_eq_mul]

theorem Paths.scale_price (A : Paths Ω α m n) (z : ℂ) :
    (A.scale z).price = ‖z‖ • A.price := by
  ext i j
  simp only [Paths.scale, Paths.price, Entry.concat_total, Entry.constant_total,
    Matrix.smul_apply, smul_eq_mul]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths
#print axioms XuGap.GroupedPaths.Paths.read
#print axioms XuGap.GroupedPaths.Paths.price
#print axioms XuGap.GroupedPaths.Paths.nonneg
#print axioms XuGap.GroupedPaths.Paths.dominated
#print axioms XuGap.GroupedPaths.Paths.mul
#print axioms XuGap.GroupedPaths.Paths.mul_read
#print axioms XuGap.GroupedPaths.Paths.mul_price
#print axioms XuGap.GroupedPaths.Paths.add
#print axioms XuGap.GroupedPaths.Paths.add_read
#print axioms XuGap.GroupedPaths.Paths.add_price
#print axioms XuGap.GroupedPaths.Paths.scale
#print axioms XuGap.GroupedPaths.Paths.scale_read
#print axioms XuGap.GroupedPaths.Paths.scale_price
