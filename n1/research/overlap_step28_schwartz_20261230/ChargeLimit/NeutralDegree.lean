import ChargeLimit.SectorWeight
import ChargeLimit.CenterHit

/-! A derivative of a degree-one insertion has degree zero. Contracted
derivatives obey the same exact filtration. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

lemma empty_aux (h : Degree j X) (hj : j = 0) (p : Component N) :
    Paper.deriv p X = 0 := by
  induction h with
  | one => exact Paper.deriv_one _
  | add _ _ ih ig => rw [map_add,ih hj,ig hj,add_zero]
  | smul z _ ih => rw [map_smul,ih hj,smul_zero]
  | append => omega

lemma reduce_aux (h : Degree j X) (hj : j = 1) (p : Component N) :
    Degree 0 (Paper.deriv p X) := by
  induction h with
  | one => rw [Paper.deriv_one]; exact Degree.zero _
  | add _ _ ih ig => rw [map_add]; exact (ih hj).add (ig hj)
  | smul z _ ih => rw [map_smul]; exact (ih hj).smul _
  | @append d A q ha _ =>
    have he : d = 0 := by omega
    rw [show gluino q = gen q from rfl,deriv_gen,empty_aux ha he,zero_mul,sub_zero]
    subst d
    split
    · exact ha
    exact Degree.zero _

lemma contraction (h : Degree j X) (p : Component N) : Degree j (delta p X) := by
  rw [Center.delta_eq]
  exact Degree.sum _ fun r => (h.derivative r).smul _

theorem extra (h : Degree 1 X) (D : FieldOp N) (p : Component N) :
    Degree 2 (Center.extra D p X) := by
  have he : Degree 1 (Center.external D X) := by
    unfold Center.external
    refine Degree.sum _ fun i => Degree.sum _ fun r => ?_
    have hr := reduce_aux h rfl i
    exact ((hr.append r).add ((contraction hr r).smul _).raise).smul _
  rw [Center.extra,Center.append_eq]
  exact (he.append p).add (contraction he p).raise

end ChargeLimit.Neutral
