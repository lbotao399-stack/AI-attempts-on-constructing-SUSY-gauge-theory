import FoEMean
import FoEDerivative

/-!
# Vanishing four-momentum implies a constant orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

theorem gen_zero (v : T.U.smooth) (h : ∀ i, T.U.P i v = 0) (x : E4) :
    (T.U.gen x v : T.H) = 0 := by
  let D := fderiv ℝ (fun y => T.U.trans y v) 0
  have k (i : Fin 4) : D (EuclideanSpace.single i 1) = 0 := by
    have a := h i
    rw [PoincareRep.P,LinearMap.smul_apply] at a
    have e := (smul_eq_zero.mp a).resolve_left (by split_ifs <;> simp)
    exact congrArg Subtype.val e
  change D x = 0
  rw [decompose x,map_sum]
  simp [k]

theorem orbit (v : T.U.smooth) (h : ∀ i, T.U.P i v = 0) (x : E4) :
    T.U.trans x v = (v : T.H) := by
  let f : ℝ → T.H := fun t => T.U.trans (t • x) v
  have d (t : ℝ) : HasDerivAt f 0 t := by
    have l : HasDerivAt (fun s : ℝ => s - t) 1 t :=
      (hasDerivAt_id t).sub_const t
    have a := line (T := T) v x
    rw [gen_zero (T := T) v h, show (0 : ℝ) = t - t from (sub_self t).symm] at a
    let L := ((T.U.trans (t • x)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
    have q := L.hasFDerivAt.comp_hasDerivAt t (a.scomp (h := fun s : ℝ => s - t) t l)
    have eq : (fun s : ℝ => L (T.U.trans ((s - t) • x) v)) = f := by
      funext s
      change T.U.trans (t • x) (T.U.trans ((s - t) • x) v) = T.U.trans (s • x) v
      rw [← T.U.trans_add,← add_smul,add_sub_cancel]
    simpa only [Function.comp_def,eq,smul_zero,map_zero] using q
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) 1 0
  simpa [f,Move.trans_zero] using e

#print axioms EuclideanEnergy.gen_zero
#print axioms EuclideanEnergy.orbit
end EuclideanEnergy
