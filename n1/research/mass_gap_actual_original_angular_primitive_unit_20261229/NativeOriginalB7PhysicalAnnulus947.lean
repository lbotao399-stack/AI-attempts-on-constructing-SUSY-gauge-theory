import XuGap.RotationTests
import Mathlib.LinearAlgebra.Span.Basic
noncomputable section
open scoped BigOperators
namespace XuGap.NativeOriginalB7PhysicalAnnulus947
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (r : ℕ → ℂ) (F : RotationTests E)

def familySeed (k : ℤ) (v : E) : ℕ → E := fun n => r n ^ k • v

def familySpace : Submodule ℂ (ℕ → E) :=
  Submodule.span ℂ (Set.range (fun kv : ℤ × E => familySeed r kv.1 kv.2))

theorem familySeed_mem (k : ℤ) (v : E) : familySeed r k v ∈ familySpace (E:=E) r :=
  Submodule.subset_span ⟨(k,v),rfl⟩

def familyApply (k : ℤ) (A : Module.End ℂ E) : Module.End ℂ (ℕ → E) where
  toFun x n := r n ^ k • A (x n)
  map_add' := by intro x y; funext n; simp [map_add,smul_add]
  map_smul' := by
    intro c x
    funext n
    change r n ^ k • A (c • x n) = c • (r n ^ k • A (x n))
    rw [map_smul,smul_comm (r n ^ k) c]

theorem familyApply_seed (nz : ∀ n, r n ≠ 0) (a b : ℤ) (A : Module.End ℂ E) (v : E) :
    familyApply r a A (familySeed r b v) = familySeed r (a+b) (A v) := by
  funext n
  simp [familyApply,familySeed,zpow_add₀ (nz n),smul_smul]

theorem familyApply_mem (nz : ∀ n, r n ≠ 0) (a : ℤ) (A : Module.End ℂ E)
    (x : ℕ → E) (hx : x ∈ familySpace (E:=E) r) :
    familyApply r a A x ∈ familySpace (E:=E) r := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨k,v⟩,rfl⟩
      rw [familyApply_seed r nz]
      exact familySeed_mem r _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy hx' hy' =>
      rw [map_add]; exact Submodule.add_mem _ hx' hy'
  | smul c x hx hx' =>
      rw [map_smul]; exact Submodule.smul_mem _ _ hx'

def familyEnd (nz : ∀ n, r n ≠ 0) (a : ℤ) (A : Module.End ℂ E) :
    Module.End ℂ (familySpace (E:=E) r) :=
  (familyApply r a A).restrict (p := familySpace (E:=E) r) (q := familySpace (E:=E) r)
    (fun x hx => familyApply_mem r nz a A x hx)

theorem familyEnd_read (nz : ∀ n, r n ≠ 0) (k : ℤ) (A : Module.End ℂ E)
    (x : familySpace (E:=E) r) (n : ℕ) :
    (familyEnd r nz k A x : ℕ → E) n = r n ^ k • A (x.val n) := rfl

def familyCutoffJet (k : ℤ) (v : E) : familySpace (E:=E) r :=
  ⟨familySeed r k v,familySeed_mem r k v⟩

/-- Physical radius-family derivatives/multiplication. Choose the
same original AnnularShape donor and actual positive r_n. The fixed
finite span, rather than arbitrary n-dependent tests, is essential
for whole-profile Wilson remainders. -/
def physicalRotationTests (nz : ∀ n, r n ≠ 0) : RotationTests (familySpace (E:=E) r) where
  p i := familyEnd r nz (-1) (F.p i)
  d i := familyEnd r nz (-1) (F.d i)
  z i := familyEnd r nz 1 (F.z i)
  y i := familyEnd r nz 1 (F.y i)
  pz i j x := by
    apply Subtype.ext
    funext n
    by_cases hij : i=j <;>
      simp [hij,familyEnd_read,map_smul,F.pz,smul_add,smul_smul,nz n]
  py i j x := by
    apply Subtype.ext
    funext n
    simp only [familyEnd_read,map_smul,F.py,smul_smul,zpow_neg_one,zpow_one]
    rw [inv_mul_cancel₀ (nz n),mul_inv_cancel₀ (nz n)]
  dy i j x := by
    apply Subtype.ext
    funext n
    by_cases hij : i=j <;>
      simp [hij,familyEnd_read,map_smul,F.dy,smul_add,smul_smul,nz n]
  dz i j x := by
    apply Subtype.ext
    funext n
    simp only [familyEnd_read,map_smul,F.dz,smul_smul,zpow_neg_one,zpow_one]
    rw [inv_mul_cancel₀ (nz n),mul_inv_cancel₀ (nz n)]
  pf i := familyCutoffJet r (-1) (F.pf i)
  df i := familyCutoffJet r (-1) (F.df i)
  pp := by
    apply Subtype.ext
    funext n
    simp [familyEnd_read,familyCutoffJet,familySeed,map_smul,F.pp]
  dd := by
    apply Subtype.ext
    funext n
    simp [familyEnd_read,familyCutoffJet,familySeed,map_smul,F.dd]
  pd i j := by
    apply Subtype.ext
    funext n
    simp [familyEnd_read,familyCutoffJet,familySeed,map_smul,F.pd]
  M := F.M
  traceless := F.traceless

#print axioms XuGap.NativeOriginalB7PhysicalAnnulus947.familySeed_mem
#print axioms XuGap.NativeOriginalB7PhysicalAnnulus947.familyApply_seed
#print axioms XuGap.NativeOriginalB7PhysicalAnnulus947.familyApply_mem
#print axioms XuGap.NativeOriginalB7PhysicalAnnulus947.familyEnd_read
#print axioms XuGap.NativeOriginalB7PhysicalAnnulus947.physicalRotationTests
end XuGap.NativeOriginalB7PhysicalAnnulus947
