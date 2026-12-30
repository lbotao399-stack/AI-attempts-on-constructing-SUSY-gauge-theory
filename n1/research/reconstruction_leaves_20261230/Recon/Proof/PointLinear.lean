import Recon.Proof.Boundary
import Recon.Proof.NearContinue
import Recon.Proof.Rotations

/-! # The node `PointLinear`

Induction on the number of points. `PointField.step` gives the equality of the averages over the first point, so the equality at the points
`cons (up σ x) (upAll σ z)`. All Euclidean points at positive increasing times are of this form, and `EuclidUnique` does the rest. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon

theorem tubeP_convex (k : ℕ) : Convex ℝ (tubeP k) := by
  intro p hp q hq a b ha hb hab
  have := tube_convex (k := k + 1) hp hq ha hb hab
  refine (congrArg (· ∈ tube (k + 1)) ?_).mp this
  funext j μ
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

namespace Linear

/-- A Euclidean point at positive increasing times, as a point of `PointField.step`. -/
theorem split {k : ℕ} {y : Fin (k + 1) → E4} (hy : y ∈ later (k + 1)) :
    ∃ σ > 0, ∃ x, ∃ z ∈ tubeP k, euclid y = Fin.cons (up σ x) (upAll σ z) := by
  let s : E4 := EuclideanSpace.single 0 (y 0 0)
  have s0 : s 0 = y 0 0 := by simp [s]
  have sn (i : Fin 3) : s i.succ = 0 := by simp [s, Fin.succ_ne_zero]
  refine ⟨y 0 0, hy.2 0, y 0 - s, euclid fun j => y j.succ - s, euclid_memP ⟨fun i j ij => ?_, fun j => ?_⟩, ?_⟩
  · simpa using hy.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr ij)
  · have := hy.1 0 j.succ (Fin.succ_pos j)
    simpa [s0] using this
  · funext j μ
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) μ
    · simp [euclid, up, s0]
    · simp [euclid, up, sn, Fin.succ_ne_zero]
    · simp [euclid, upAll, s0]; ring
    · simp [euclid, upAll, sn, Fin.succ_ne_zero]

theorem later_nonempty (k : ℕ) : ∃ x, x ∈ later k :=
  ⟨fun j => EuclideanSpace.single 0 ((j.val : ℝ) + 1), fun i j ij => by simpa using ij, fun j => by simp; positivity⟩

end Linear

open Linear

/-- **The node `PointLinear`.** -/
theorem pointLinear : PointLinear := by
  intro T _ κ _ A hA k
  induction k with
  | zero => exact fun V j => j.elim0
  | succ k ih =>
    intro V j a X Y z hz
    refine ext_inner_left ℂ fun u => ?_
    rw [inner_add_right, inner_smul_right]
    let f (W : T.L) (z : Fin (k + 1) → Fin 4 → ℂ) : ℂ := ⟪u, (A (k + 1) (Function.update V j W) z : T.H)⟫_ℂ
    have df (W) : DifferentiableOn ℂ (f W) (tubeP (k + 1)) := hA.hol _ _ u
    -- the averages over the first point
    have at_step {σ : ℝ} (hσ : 0 < σ) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) :
        (fun x => f (a • X + Y) (Fin.cons (up σ x) (upAll σ z))) =
          fun x => a * f X (Fin.cons (up σ x) (upAll σ z)) + f Y (Fin.cons (up σ x) (upAll σ z)) := by
      have cp : Continuous fun x : E4 => (Fin.cons (up σ x) (upAll σ z) : Fin (k + 1) → Fin 4 → ℂ) := by
        refine continuous_pi fun j => Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero]; exact continuous_pi fun μ => by unfold up; fun_prop
        · simp only [Fin.cons_succ]; exact continuous_const
      have c (W) : Continuous fun x => f W (Fin.cons (up σ x) (upAll σ z)) :=
        (df W).continuousOn.comp_continuous cp fun x => step_mem hz x hσ
      refine Near.eq_of_tests (c _) ((continuous_const.mul (c X)).add (c Y)) fun h ch => ?_
      have i (W) : Integrable fun x => h x * f W (Fin.cons (up σ x) (upAll σ z)) :=
        (h.continuous.mul (c W)).integrable_of_hasCompactSupport ch.mul_right
      have st (W) : ∫ x, h x * f W (Fin.cons (up σ x) (upAll σ z)) = _ := hA.step k (Function.update V j W) h ch σ hσ z hz u
      have key : T.field (Function.update V j (a • X + Y) 0) h (A k (fun i => Function.update V j (a • X + Y) i.succ) z) =
          a • T.field (Function.update V j X 0) h (A k (fun i => Function.update V j X i.succ) z) +
            T.field (Function.update V j Y 0) h (A k (fun i => Function.update V j Y i.succ) z) := by
        refine Fin.cases ?_ (fun j => ?_) j
        · have t (W : T.L) : (fun i : Fin k => Function.update V 0 W i.succ) = fun i => V i.succ := by
            funext i; simp [Fin.succ_ne_zero]
          simp only [t, Function.update_self, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        · have t (W : T.L) : (fun i : Fin k => Function.update V j.succ W i.succ) = Function.update (fun i => V i.succ) j W := by
            funext i; simp [Function.update_apply]
          have e : A k (Function.update (fun i => V i.succ) j (a • X + Y)) z =
              a • A k (Function.update (fun i => V i.succ) j X) z + A k (Function.update (fun i => V i.succ) j Y) z :=
            Subtype.ext (ih _ j a X Y z hz)
          have n (W : T.L) : Function.update V j.succ W 0 = V 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          simp only [t, n, e, map_add, map_smul]
      have r (x : E4) : h x * (a * f X (Fin.cons (up σ x) (upAll σ z)) + f Y (Fin.cons (up σ x) (upAll σ z))) =
          a * (h x * f X (Fin.cons (up σ x) (upAll σ z))) + h x * f Y (Fin.cons (up σ x) (upAll σ z)) := by ring
      simp only [r]
      rw [integral_add ((i X).const_mul a) (i Y), integral_const_mul, st, st, st, key]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_right, inner_smul_right]
    obtain ⟨x, hx⟩ := later_nonempty (k + 1)
    refine euclidUnique (k + 1) (tubeP (k + 1)) (tubeP_open _) (tubeP_convex _) (f (a • X + Y)) (fun z => a * f X z + f Y z) (df _)
      (((df X).const_mul a).add (df Y)) x (euclid_memP hx) ?_ hz
    filter_upwards [(later_open _).mem_nhds hx] with y hy
    obtain ⟨σ, hσ, p, z, hz, e⟩ := split hy
    rw [e]
    exact congrFun (at_step hσ hz) p

example : PointLinear := pointLinear

end Recon
