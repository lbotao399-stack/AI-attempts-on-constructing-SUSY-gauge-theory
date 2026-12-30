import XuGap.CommonFieldsInput
import XuGap.ActualFilledCenteredNative948

/-!
# Finitely generated families of observable polynomials

Regularity is tested against all pointwise continuous linear readings.
This avoids assigning a spurious norm to the free observable algebra.
-/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFilledCenteredNative948
namespace XuGap.WardContact

variable {n : ℕ}

def Regular (F : Config n → Obs n) : Prop :=
  ∀ L : Config n → Obs n →ₗ[ℂ] ℂ, (∀ x, Continuous (fun U => L U x)) →
    Continuous (fun U => L U (F U))

variable {F G : Config n → Obs n}

theorem regular_const (x : Obs n) : Regular (fun _ : Config n => x) :=
  fun _ h => h x

theorem regular_add (h : Regular F) (k : Regular G) :
    Regular (fun U => F U + G U) := by
  intro L hl
  simp only [map_add]
  exact (h L hl).add (k L hl)

theorem regular_scale {c : Config n → ℂ} (hc : Continuous c) (h : Regular F) :
    Regular (fun U => c U • F U) := by
  intro L hl
  simp only [map_smul,smul_eq_mul]
  exact hc.mul (h L hl)

theorem regular_sum {ι : Type*} [Fintype ι] (A : Config n → ι → Obs n)
    (ha : ∀ i, Regular (fun U => A U i)) :
    Regular (fun U => ∑ i, A U i) := by
  intro L hl
  simp only [map_sum]
  exact continuous_finset_sum _ (fun i _ => ha i L hl)

theorem regular_mul (h : Regular F) (k : Regular G) :
    Regular (fun U => F U * G U) := by
  intro L hl
  apply k (fun U => (L U).comp (LinearMap.mul ℂ (Obs n) (F U)))
  intro x
  apply h (fun U => (L U).comp ((LinearMap.mul ℂ (Obs n)).flip x))
  exact fun y => hl (y * x)

theorem regular_row [NeZero n] {f : Config n → NativeRow n} (hf : Continuous f) :
    Regular (fun U => row (f U)) := by
  apply regular_sum (fun U i => f U i • FreeAlgebra.ι ℂ i)
  intro i
  exact regular_scale ((continuous_apply i).comp hf) (regular_const _)

theorem continuous_fine {f g : Config n → NativeRow n} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun U => fineContact (f U) (g U) := by
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact (((continuous_apply i).comp hf).mul continuous_const).mul ((continuous_apply j).comp hg)

#print axioms XuGap.WardContact.Regular
#print axioms XuGap.WardContact.regular_const
#print axioms XuGap.WardContact.regular_add
#print axioms XuGap.WardContact.regular_scale
#print axioms XuGap.WardContact.regular_sum
#print axioms XuGap.WardContact.regular_mul
#print axioms XuGap.WardContact.regular_row
#print axioms XuGap.WardContact.continuous_fine

end XuGap.WardContact
