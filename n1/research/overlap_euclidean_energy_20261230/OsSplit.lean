import OsFourClaim
import OsTranslate

/-!
# Separating time from the tangent plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem time_at_zero (s : ℝ) : time s 0 = s := by
  simp [time,EuclideanSpace.single_apply]

theorem time_as_smul (s : ℝ) : time s = s • EuclideanSpace.single 0 1 := by
  ext i
  simp only [time,EuclideanSpace.single_apply,PiLp.smul_apply,smul_eq_mul]
  split <;> simp

def spatial (x : E4) : tangent :=
  ⟨x - time (x 0),by
    change x 0 - time (x 0) 0 = 0
    rw [time_at_zero,sub_self]⟩

theorem spatial_at_time (s : ℝ) : spatial (time s) = 0 := by
  apply Subtype.ext
  change time s - time (time s 0) = 0
  rw [time_at_zero,sub_self]

theorem spatial_at_zero : spatial 0 = 0 := by rw [← time_zero,spatial_at_time]

theorem spatial_at_space (x : tangent) : spatial x = x := by
  apply Subtype.ext
  change (x : E4) - time (x.val 0) = x.val
  rw [show x.val 0 = 0 from x.property,time_zero,sub_zero]

theorem spatial_add (x y : E4) : spatial (x+y) = spatial x + spatial y := by
  apply Subtype.ext
  change x+y - time (x 0 + y 0) = (x - time (x 0)) + (y - time (y 0))
  rw [time_add]
  abel

theorem time_coordinate : Continuous (fun x : E4 => x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).continuous

theorem spatial_continuous : Continuous spatial := by
  have c : Continuous time := by
    rw [show time = fun s : ℝ => s • (EuclideanSpace.single 0 1 : E4) from funext time_as_smul]
    exact continuous_id.smul continuous_const
  exact (continuous_id.sub (c.comp time_coordinate)).subtype_mk _

theorem recombine (x : E4) : (spatial x : E4) + time (x 0) = x :=
  sub_add_cancel _ _

#print axioms OsReflection.time_at_zero
#print axioms OsReflection.time_as_smul
#print axioms OsReflection.spatial
#print axioms OsReflection.spatial_at_time
#print axioms OsReflection.spatial_at_zero
#print axioms OsReflection.spatial_at_space
#print axioms OsReflection.spatial_add
#print axioms OsReflection.time_coordinate
#print axioms OsReflection.spatial_continuous
#print axioms OsReflection.recombine
end OsReflection
