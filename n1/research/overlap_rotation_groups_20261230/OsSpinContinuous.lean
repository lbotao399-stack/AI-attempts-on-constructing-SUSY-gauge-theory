import OsSpinClaim
import OsDense
import OsForm

/-!
# Continuity of the spin orbit from the Euclidean scalar coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
variable {h : List L → ℂ} (k : SpinWords M h)

theorem spin_coeff (u v : Word R →₀ ℂ) :
    Continuous (fun A => form (kernel R h) u (k.rotate A v)) := by
  induction u using generate with
  | zero => simp [form];exact continuous_const
  | add u v a b => simp only [add_left];exact a.add b
  | scale c u a => simp only [smul_left];exact continuous_const.mul a
  | single u =>
    induction v using generate with
    | zero => simp [form];exact continuous_const
    | add v w a b => simp only [map_add,add_right];exact a.add b
    | scale c v a => simp only [map_smul,smul_right];exact continuous_const.mul a
    | single v => exact k.continuous u v

theorem spin_strong (e : Realizes (kernel R h) S) :
    letI := S.normed
    letI := S.inner
    ∀ W : rotations →* (S.H ≃ₗᵢ[ℂ] S.H),
    (∀ A v, W A (S.read v) = S.read (k.rotate A v)) →
    ∀ v, Continuous (fun A => W A v) := by
  letI := S.normed
  letI := S.inner
  intro W j v
  have d (u : Word R →₀ ℂ) : Continuous (fun A => W A (S.read u)) := by
    apply continuous_vectors
    · simp only [LinearIsometryEquiv.inner_map_map]
      exact continuous_const
    · intro B
      have c : Continuous (fun A => ⟪W B (S.read u),W A (S.read u)⟫_ℂ) := by
        simp only [j,e.1]
        exact spin_coeff k _ _
      simpa only [Complex.star_def,inner_conj_symm] using c.star
  have p : Continuous (fun x : rotations × S.H => W x.1 x.2) := by
    refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1 S.dense
      (fun A => (W A).isometry.lipschitz) ?_
    rintro _ ⟨u,rfl⟩
    exact d u
  exact p.comp (continuous_id.prodMk continuous_const)

#print axioms OsReflection.spin_coeff
#print axioms OsReflection.spin_strong
end OsReflection
