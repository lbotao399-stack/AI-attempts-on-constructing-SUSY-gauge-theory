import FdSharpRate
import FdSharpJoint

/-!
# Differentiate simultaneous real-time motion of a ket and a bra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point
variable {S : MatrixForm T}

theorem constant_limit {V : T.L} {N m : ℕ} (b : Bilateral T S V N m) (f : Test)
    {u y : ℝ → T.U.smooth} {v w : T.U.smooth}
    (p : Tendsto (fun t => (T.U.energy N (u t) : T.H)) (𝓝[≠] 0) (𝓝 (T.U.energy N v : T.H)))
    (q : Tendsto (fun t => (T.U.energy m (y t) : T.H)) (𝓝[≠] 0) (𝓝 (T.U.energy m w : T.H))) :
    Tendsto (fun t => S V f (u t) (y t)) (𝓝[≠] 0) (𝓝 (S V f v w)) := by
  obtain ⟨C,P,-,d⟩ := b
  exact form_limit (fun _ => S V f) N m (C * sn P f) (fun _ => d f) p q tendsto_const_nhds

theorem pair_quotient (V : T.L) (f : Test) (v w : T.U.smooth) (t : ℝ) :
    S V f (quotient T v t) (T.U.move (clock t) w) + S V f v (quotient T w t) =
      t⁻¹ • (S V f (T.U.move (clock t) v) (T.U.move (clock t) w) - S V f v w) := by
  unfold quotient
  rw [map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,map_smulₛₗ,map_sub,
    Complex.conj_ofReal,Complex.coe_smul,Complex.coe_smul,← smul_add,
    sub_add_sub_cancel]

theorem pair_derivative {V : T.L} {N m : ℕ} (b : Bilateral T S V N m) (f : Test)
    (v w : T.U.smooth) :
    HasDerivAt (fun t : ℝ => S V f (T.U.move (clock t) v) (T.U.move (clock t) w))
      (S V f (velocity T v) w + S V f v (velocity T w)) 0 := by
  have p := constant_limit b f (quotient_limit v N) (clock_limit w m)
  have q := constant_limit b f (u := fun _ => v) (v := v) tendsto_const_nhds (quotient_limit w m)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (p.add q).congr' (Eventually.of_forall fun t => ?_)
  simp only [zero_add,clock_zero,moved_zero]
  exact pair_quotient V f v w t

open scoped GoT.LineDeriv

theorem profile_derivative {V : T.L} {N m : ℕ} (b : Bilateral T S V N m)
    (f : Test) (v w : T.U.smooth) :
    HasDerivAt (fun t : ℝ => S V (tr (-clock t) f) v w) (S V (dt 0 f) v w) 0 := by
  obtain ⟨C,P,d⟩ := profile_est b v w
  let a : E4 := EuclideanSpace.single 0 1
  have k := Deriv.hasDerivAt_tr (profile S V v w) P C d f (-a)
  have u : ∂_{-a} f = -dt 0 f := by
    ext x
    change (∂_{-a} f) x = -(dt 0 f x)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,dt_apply,map_neg]
  simp only [u,map_neg,neg_neg,smul_neg] at k
  exact k

#print axioms FieldReconstruction.constant_limit
#print axioms FieldReconstruction.pair_quotient
#print axioms FieldReconstruction.pair_derivative
#print axioms FieldReconstruction.profile_derivative
end FieldReconstruction
