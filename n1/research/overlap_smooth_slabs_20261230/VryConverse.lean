import VryClaim
import EbTEnd

/-!
# The dyadic diagonal test is equivalent to a bound on the free span
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open SlabCoefficients SlabDensity SlabTrace InsertionEstimate
namespace MovingSlabs
variable {T : Theory}

variable {I : Type} {E : I → T.U.smooth} {G : I → I → ℂ}
    {a : SlabDensity.Pair I} {R : ℝ}

theorem reflected_bound (g : Gram E G) (r : SlabFields.Reflected G a.A a.D)
    (h : ∀ x, ‖q E (a.A x)‖ ≤ R * ‖q E x‖) (v : I →₀ ℂ) :
    ‖q E (a.D v)‖ ≤ R * ‖q E v‖ := by
  by_cases d : q E (a.D v) = 0
  · rw [d,norm_zero]
    exact (norm_nonneg _).trans (h v)
  let u := a.D v
  have p : 0 < ‖q E u‖ := norm_pos_iff.mpr d
  apply le_of_mul_le_mul_left _ p
  calc
    ‖q E u‖ * ‖q E u‖ = ‖⟪q E u,q E u⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two]
    _ = ‖⟪q E (a.A u),q E v⟫_ℂ‖ := by rw [SlabFields.adjoint_span (gram g) r]
    _ ≤ _ := (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (h u) (norm_nonneg _)).trans_eq (by ring))

theorem power_bound (g : Gram E G) (r : SlabFields.Reflected G a.A a.D)
    (p : 0 ≤ R) (h : ∀ x, ‖q E (a.A x)‖ ≤ R * ‖q E x‖) (v : I →₀ ℂ) (j : ℕ) :
    ‖q E (((a.D*a.A)^j) v)‖ ≤ R^(2*j) * ‖q E v‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    exact (reflected_bound g r h _).trans ((mul_le_mul_of_nonneg_left
      ((h _).trans (mul_le_mul_of_nonneg_left ih p)) p).trans_eq (by rw [Nat.mul_succ,pow_add];ring))

theorem converse : ConverseClaim := by
  intro T I E G g a R
  constructor
  · intro b
    exact ⟨b.1,b.rate,SlabFields.estimate (gram g) b.rate b.1 b.growth⟩
  rintro ⟨r,p,h⟩
  refine ⟨r,1,R,le_rfl,p,(one_mul R).le,fun i => ?_⟩
  let v := atom i
  refine ⟨‖q E v‖^2,sq_nonneg _,Eventually.of_forall fun j => ⟨0,Nat.zero_le _,?_⟩⟩
  rw [← gram g]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (power_bound g r p h v (2^j)) (norm_nonneg _)).trans_eq (by unfold v;ring))

#print axioms MovingSlabs.reflected_bound
#print axioms MovingSlabs.power_bound
#print axioms MovingSlabs.converse
end MovingSlabs
