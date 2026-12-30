import QlData

/-!
# Every fixed vector is killed by both chiralities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem star_other (d : Data T) (a : Fin 2) (v w : T.U.smooth) :
    ⟪(w : T.H),(T.Q a v : T.H)⟫_ℂ = -⟪(T.Qb a w : T.H),(v : T.H)⟫_ℂ := by
  rw [← inner_conj_symm, ← neg_eq_iff_eq_neg.mpr (d.star a w v), map_neg, inner_conj_symm]

theorem fixed_momentum {v : T.U.smooth} (h : Fixed T v) (μ : Fin 4) : T.U.P μ v = 0 := by
  have z (e : E4) : T.U.gen e v = 0 := by
    apply Subtype.ext
    change fderiv ℝ (fun x => T.U.trans x v) 0 e = (0 : T.H)
    rw [show (fun x => T.U.trans x v) = (fun _ => (v : T.H)) from funext h]
    simp
  rw [PoincareRep.P, LinearMap.smul_apply, z, smul_zero]

theorem kills : KillsFixed := by
  intro T d v h a
  have r : T.Q a (T.Qb a v) + T.Qb a (T.Q a v) = 0 := by
    change (T.Q a * T.Qb a + T.Qb a * T.Q a) v = 0
    rw [d.diagonal]
    simp [LinearMap.sum_apply, fixed_momentum h]
  have k := congrArg (fun u : T.U.smooth => ⟪(v : T.H),(u : T.H)⟫_ℂ) r
  simp only [Submodule.coe_add, Submodule.coe_zero, inner_add_right, inner_zero_right] at k
  rw [star_other d a (T.Qb a v) v, d.star a (T.Q a v) v] at k
  have e := congrArg Complex.re k
  simp only [Complex.add_re, Complex.neg_re, Complex.zero_re, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow] at e
  change -(Complex.ofReal (‖(T.Qb a v : T.H)‖ ^ 2)).re +
    -(Complex.ofReal (‖(T.Q a v : T.H)‖ ^ 2)).re = 0 at e
  rw [Complex.ofReal_re, Complex.ofReal_re] at e
  have l : ‖(T.Q a v : T.H)‖ = 0 := by nlinarith [sq_nonneg ‖(T.Qb a v : T.H)‖]
  have b : ‖(T.Qb a v : T.H)‖ = 0 := by nlinarith [sq_nonneg ‖(T.Q a v : T.H)‖]
  exact ⟨Subtype.ext (norm_eq_zero.mp l), Subtype.ext (norm_eq_zero.mp b)⟩

#print axioms ChargeLift.star_other
#print axioms ChargeLift.fixed_momentum
#print axioms ChargeLift.kills
end ChargeLift
