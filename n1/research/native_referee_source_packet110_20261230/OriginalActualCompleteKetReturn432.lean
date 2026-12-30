import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-! Literal original Chain(2),(4) in source exterior coordinates.
Raw X acts by RIGHT contraction, since X is appended on the right
of the previous ordered coefficient. All full kets and their local
first correction are retained; no Gaussian replacement. -/
namespace OriginalActualCompleteKetReturn
open scoped Matrix BigOperators
open CliffordAlgebra
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def rawX (d : Module.Dual ℂ V) (v : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra ℂ V :=
  contractRight (Q := (0 : QuadraticForm ℂ V)) v d

def chain (S : V →ₗ[ℂ] W) : ExteriorAlgebra ℂ V →ₐ[ℂ] ExteriorAlgebra ℂ W :=
  ExteriorAlgebra.map S

theorem actualChain_rawX (S : V →ₗ[ℂ] W) (d : Module.Dual ℂ W)
    (v : ExteriorAlgebra ℂ V) :
    rawX d (chain S v) = chain S (rawX (d.comp S) v) := by
  unfold rawX chain
  induction v using CliffordAlgebra.right_induction with
  | algebraMap r => simp [contractRight_algebraMap]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul_ι m a ha =>
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, contractRight_mul_ι,
      map_sub, map_smul, LinearMap.comp_apply, ha]

def vacuum (v : ExteriorAlgebra ℂ V) : ℂ := ExteriorAlgebra.algebraMapInv v

theorem actualChain_vacuum (S : V →ₗ[ℂ] W) (v : ExteriorAlgebra ℂ V) :
    vacuum (chain S v) = vacuum v := by
  unfold vacuum chain
  induction v using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [ExteriorAlgebra.algebraMapInv]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- True ordered two-X source coefficient on the WHOLE incoming
ket: apply rightmost field first, then left field, then empty bra. -/
def fullMixedRead (d e : Module.Dual ℂ V) (v : ExteriorAlgebra ℂ V) : ℂ :=
  vacuum (rawX d (rawX e v))

theorem actualChain_fullMixedRead (S : V →ₗ[ℂ] W) (d e : Module.Dual ℂ W)
    (v : ExteriorAlgebra ℂ V) :
    fullMixedRead d e (chain S v) =
      fullMixedRead (d.comp S) (e.comp S) v := by
  unfold fullMixedRead
  rw [actualChain_rawX, actualChain_rawX, actualChain_vacuum]

/-- The true finite first jet of a full unmarked local ket, already
including the actual local W_hat exterior correction and vacuum. -/
structure LocalKetJet (V : Type*) [AddCommGroup V] [Module ℂ V] where
  base : ExteriorAlgebra ℂ V
  first : ExteriorAlgebra ℂ V

def pushJet (S : V →ₗ[ℂ] W) (K : LocalKetJet V) : LocalKetJet W :=
  ⟨chain S K.base, chain S K.first⟩

/-- Quotient derivative in the original finite local read; no
assumption on Gaussianity or independent scalar at endpoint. -/
def localRead (d e : Module.Dual ℂ V) (K : LocalKetJet V) : ℂ :=
  fullMixedRead d e K.first / vacuum K.base -
    fullMixedRead d e K.base * vacuum K.first / (vacuum K.base)^2

theorem actualChain_localRead (S : V →ₗ[ℂ] W) (d e : Module.Dual ℂ W)
    (K : LocalKetJet V) :
    localRead d e (pushJet S K) = localRead (d.comp S) (e.comp S) K := by
  simp only [localRead, pushJet, actualChain_fullMixedRead, actualChain_vacuum]

/-- Local endpoint difference: actual complete fine correction and
actual coarse correction, same scalar read with full contractions. -/
def localReturn (S : V →ₗ[ℂ] W) (d e : Module.Dual ℂ W)
    (fine : LocalKetJet V) (coarse : LocalKetJet W) : ℂ :=
  localRead d e (pushJet S fine) - localRead d e coarse

theorem actual_local_coboundary (S : V →ₗ[ℂ] W) (d e : Module.Dual ℂ W)
    (fine : LocalKetJet V) (coarse : LocalKetJet W) :
    localReturn S d e fine coarse =
      localRead (d.comp S) (e.comp S) fine - localRead d e coarse := by
  rw [localReturn, actualChain_localRead]

abbrev Slot := XuGap.ActualFiniteSU2OverlapU01.Slot
abbrev NativeVec (n : ℕ) := Slot n → ℂ

def nativeRow {n : ℕ} (f : NativeVec n) : Module.Dual ℂ (NativeVec n) where
  toFun := fun v => dotProduct f v
  map_add' v w := by simp [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem actualNativeRow_pull {n m : ℕ}
    (S : Matrix (Slot m) (Slot n) ℂ) (f : NativeVec m) :
    (nativeRow f).comp S.mulVecLin = nativeRow (S.vecMul f) := by
  apply LinearMap.ext
  intro v
  change dotProduct f (S.mulVec v) = dotProduct (S.vecMul f) v
  exact (Matrix.dotProduct_mulVec _ _ _)

theorem actualNativeCompleteKet_coboundary {n m : ℕ}
    (S : Matrix (Slot m) (Slot n) ℂ) (f g : NativeVec m)
    (fine : LocalKetJet (NativeVec n)) (coarse : LocalKetJet (NativeVec m)) :
    localReturn S.mulVecLin (nativeRow f) (nativeRow g) fine coarse =
      localRead (nativeRow (S.vecMul f)) (nativeRow (S.vecMul g)) fine -
      localRead (nativeRow f) (nativeRow g) coarse := by
  rw [actual_local_coboundary, actualNativeRow_pull, actualNativeRow_pull]

end
end OriginalActualCompleteKetReturn
#print axioms OriginalActualCompleteKetReturn.actualChain_rawX
#print axioms OriginalActualCompleteKetReturn.actualChain_vacuum
#print axioms OriginalActualCompleteKetReturn.actualChain_fullMixedRead
#print axioms OriginalActualCompleteKetReturn.actualChain_localRead
#print axioms OriginalActualCompleteKetReturn.actual_local_coboundary
#print axioms OriginalActualCompleteKetReturn.actualNativeRow_pull
#print axioms OriginalActualCompleteKetReturn.actualNativeCompleteKet_coboundary
