import ChargeLimit.CloverAxes

/-! Exact signed-coordinate covariance, including the offset of
the insertion sublattice. No continuum limit is used. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite

namespace Axes
variable (R : Axes)

def pull (U : GaugeField N) : GaugeField N := fun e =>
  link U (R.fine e.1) (R.perm e.2) (R.rev e.2)

lemma fine_sub (x : Lattice N) (i : Fin 4) :
    R.fine (x - unitStep i) = R.fine x + step (R.perm i) (!(R.rev i)) := by
  rw [sub_eq_add_neg]
  change R.fine (x + step i true) = _
  rw [fine_add,fine_step]
  cases R.rev i <;> rfl

theorem link_pull (U : GaugeField N) (x : Lattice N) (i : Fin 4) (s : Bool) :
    link (R.pull U) x i s = link U (R.fine x) (R.perm i) (s ^^ R.rev i) := by
  cases s
  · simp [pull,link]
  change (link U (R.fine (x-unitStep i)) (R.perm i) (R.rev i))⁻¹ = _
  rw [fine_sub]
  have h := link_back U (R.fine x) (R.perm i) (!(R.rev i))
  rw [Bool.not_not] at h
  rw [h,inv_inv]
  cases R.rev i <;> rfl

theorem loop_pull (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (s t : Bool) :
    loop (R.pull U) x i j s t =
      loop U (R.fine x) (R.perm i) (R.perm j) (s ^^ R.rev i) (t ^^ R.rev j) := by
  simp only [loop,link_pull,fine_add,fine_step]

lemma signed_average (r q : Bool) (F : Bool → Bool → ℂ) :
    (∑ s, ∑ t, ori s * ori t * F (s ^^ r) (t ^^ q)) =
      ori r * ori q * ∑ s, ∑ t, ori s * ori t * F s t := by
  cases r <;> cases q <;> simp [ori] <;> ring

theorem curvature_pull (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    curvature (R.pull U) x i j a =
      ori (R.rev i) * ori (R.rev j) * curvature U (R.fine x) (R.perm i) (R.perm j) a := by
  simp only [curvature,loop_pull]
  rw [signed_average _ _ (fun s t => color (loop U (R.fine x) (R.perm i) (R.perm j) s t) a)]
  ring

theorem strength_pull (U : GaugeField (N*2)) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    strength (R.pull U) x i j a =
      ori (R.rev i) * ori (R.rev j) * strength U (R.coarse x) (R.perm i) (R.perm j) a := by
  rw [strength,curvature_pull,odd,strength]

end Axes
end ChargeLimit.Clover
