import NativeFlow.Track
import NativeFlow.Directions

/-! Short (3) uses the spacing for each derivative, whereas Columns uses the profile radius. The conversion acts on the right of the incoming matrix. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}
variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {R W : List (Layer Field d)} {A : Start d}

def smallUnit (tr : Trajectory) (w : Width) (q : ℕ) : ℂ :=
  mesh tr q / radius tr w q

theorem small_ne (tr : Trajectory) (w : Width) (q : ℕ) :
    smallUnit tr w q ≠ 0 := div_ne_zero (mesh_ne _ _) (radius_ne _ _ _)

theorem little (tr : Trajectory) (w : Width) (q : ℕ) :
    smallUnit tr w q = ((w.b q : ℂ)^2)⁻¹ := by
  rw [smallUnit,radius,mul_comm,div_mul_eq_div_div,div_self (mesh_ne _ _),one_div]

theorem restore (tr : Trajectory) (w : Width) (q : ℕ)
    (J : Label →ₗ[ℂ] Raw) (x : Rows Field Unit d) :
    writeAt J (radius tr w q) d (scale (smallUnit tr w q) Unit d x) =
      writeAt J (mesh tr q) d x := by
  rw [writeAt,writeAt,LinearMap.comp_apply,LinearMap.comp_apply,product,smallUnit,
    mul_div_cancel₀ _ (radius_ne _ _ _)]

theorem extra_profile (A : Start d) (r : ℂ) (x : Rows Field Unit d) :
    A.E r x = A.E 1 (scale r Unit d x) := by
  funext i
  rw [A.E_at,A.E_at]
  apply Finset.sum_congr rfl
  intro j _
  by_cases u : lower i j
  · rw [A.insert_at r u,A.insert_at 1 u,component,map_smul,map_smul,Pi.smul_apply,
      one_pow,one_smul]
  · rw [A.absent r u,A.absent 1 u,LinearMap.zero_apply,LinearMap.zero_apply]

theorem returned (tr : Trajectory) (w : Width) (q : ℕ)
    (A : Start d) (x : Rows Field Unit d) :
    scale (smallUnit tr w q) Unit d
      (scale (smallUnit tr w q)⁻¹ Unit d (A.E (smallUnit tr w q) x)) =
      A.E 1 (scale (smallUnit tr w q) Unit d x) := by
  rw [product,mul_inv_cancel₀ (small_ne _ _ _),scalar_one,extra_profile]

end NativeFlow

#print axioms NativeFlow.small_ne
#print axioms NativeFlow.little
#print axioms NativeFlow.restore
#print axioms NativeFlow.extra_profile
#print axioms NativeFlow.returned
