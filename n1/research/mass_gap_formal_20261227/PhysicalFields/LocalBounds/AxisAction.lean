import LocalBounds.MeanForms
import LocalBounds.ObservedSlots
/-! Compute the observed Cartan action on the first tensor and the
translation of a dotted primitive. Mixed supercharges give covariance
of the actual derivative, including its normalisation. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable {E W J : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    {R₀ : RotationFields V} {A' : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J}

theorem Compose.cartan_column (u : ℂ) (i : Fin 2) :
    matrixColumn (complexAxis u) i = Complex.exp (leftHalf i * u) • leftUnit i := by
  fin_cases i <;> simp [complexAxis,matrixColumn,leftHalf,leftUnit] <;>
    congr 2 <;> ring

theorem Compose.axis_undotted (u : ℂ) (i : Fin 2) :
    spinorProduct (complexAxis u : Mat2) (leftUnit i) =
      Complex.exp (leftHalf i * u) • leftUnit i := by
  rw [← cartan_column]
  fin_cases i <;> simp [spinorProduct,matrixColumn,leftUnit]

theorem Compose.axis_translation (c : chargeColumns M A) (u : ℂ) (i : Fin 2) (y : Z) (b : V) :
    A (complexAxis u) (D1.pz M y i b) =
      Complex.exp (leftHalf i * u) • D1.pz M (axisPair (conj u) y) i (A (complexAxis u) b) := by
  have e := congrArg (A (complexAxis u)) (mixed_column M y i b)
  rw [map_add,map_smul,column_right c,c.1,c.1,column_right c,spin_mixed] at e
  rw [smul_right_injective V (by norm_num : (2:ℂ) ≠ 0) e.symm,cartan_column,complex_axis_dotted]
  fin_cases i <;> simp [leftUnit,D1.mix]

theorem Compose.axis_gradient (c : chargeColumns M A) (h : shellAxis A shell)
    (i : Fin 2) (y : Z) (hx : x ∈ rightObserved A) :
    shell.rotation (D1.pz M y i x) = leftHalf i • D1.pz M y i x := by
  apply shell_axis_read h
  intro l
  let f (u : ℂ) := l (D1.pz M (axisPair u y) i (A (complexAxis (conj u)) x))
  refine ⟨f,?_,fun u => ?_⟩
  · have d := axis_pair_diff y
    simp only [f,D1.pz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
    exact (d.fst.mul (hx (l.comp (M.deriv i 0)))).add (d.snd.mul (hx (l.comp (M.deriv i 1))))
  · dsimp only [f]
    rw [axis_translation c,map_smul,smul_eq_mul,starRingEnd_self_apply]

theorem Compose.axis_bilinear (Y : Z →ₗ[ℂ] Z →ₗ[ℂ] V) (l : V →ₗ[ℂ] ℂ) (y : Z) :
    DifferentiableAt ℂ (fun u => l (Y (axisPair u y) (axisPair u y))) 0 := by
  have d := axis_pair_diff y
  have e (u : ℂ) : l (Y (axisPair u y) (axisPair u y)) =
      (axisPair u y).1 * l (Y (1,0) (axisPair u y)) +
      (axisPair u y).2 * l (Y (0,1) (axisPair u y)) := by
    have a : axisPair u y = (axisPair u y).1 • ((1,0) : Z) + (axisPair u y).2 • ((0,1) : Z) := by
      ext <;> simp
    rw [congrArg Y a]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  simp_rw [e]
  exact (d.fst.mul (observed_finite (l.comp (Y (1,0))) d)).add
    (d.snd.mul (observed_finite (l.comp (Y (0,1))) d))

theorem Compose.axis_first {X : firstForm V} (h : shellAxis A shell) (a₀ : firstTensor A X)
    (i : Fin 2) (y : Z) :
    shell.rotation (X (leftUnit i) y y) = leftHalf i • X (leftUnit i) y y := by
  apply shell_axis_read h
  intro l
  refine ⟨_,axis_bilinear (X (leftUnit i)) l y,fun u => ?_⟩
  rw [a₀,axis_undotted,complex_axis_dotted,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,smul_eq_mul]

#print axioms XuGap.Compose.cartan_column
#print axioms XuGap.Compose.axis_undotted
#print axioms XuGap.Compose.axis_translation
#print axioms XuGap.Compose.axis_gradient
#print axioms XuGap.Compose.axis_bilinear
#print axioms XuGap.Compose.axis_first
end XuGap
