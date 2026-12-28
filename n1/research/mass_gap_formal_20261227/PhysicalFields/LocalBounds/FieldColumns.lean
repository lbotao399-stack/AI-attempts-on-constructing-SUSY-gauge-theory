import LocalBounds.DiagonalTurn
import LocalBounds.SlotColumns
import LocalBounds.FieldPacket
/-! Derive the full charge columns from the compact tests when
they separate fields. Pass to arbitrary spinors and commute the
actual spacetime derivative by the mixed anticommutator. -/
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
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}


def Compose.chargeColumns (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) : Prop :=
  (∀ r i b, A r (M.Q i b) = D1.mix (matrixColumn r i) M.Q (A r b)) ∧
  (∀ r i b, A r (M.bar i b) = D1.barz M (bar (matrixColumn r i)) (A r b))

theorem Compose.separated_charges (h : sampleLabels M encode label)
    (cov : slotCovariant T M encode A) (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (sep : compactKernel M encode = ⊥) : chargeColumns M A :=
  ⟨slot_left h cov law unit mul strong motion sep,slot_right h cov law unit mul strong motion sep⟩

theorem Compose.column_left (c : chargeColumns M A) (r : SL2) (z : Z) (b : V) :
    A r (D1.mix (bar z) M.Q b) =
      D1.mix (bar (dottedImage r z)) M.Q (A r b) := by
  simp only [D1.mix,LinearMap.add_apply,LinearMap.smul_apply,bar,map_add,map_smul,c.1,
    matrixColumn,dottedImage,pullSpinor,spinTranspose,spinorProduct,
    Matrix.conjTranspose_apply,Matrix.transpose_apply,Complex.star_def,map_mul,starRingEnd_self_apply]
  module

theorem Compose.column_right (c : chargeColumns M A) (r : SL2) (z : Z) (b : V) :
    A r (D1.barz M z b) = D1.barz M (dottedImage r z) (A r b) := by
  simp only [D1.barz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,bar,map_add,map_smul,c.2,
    matrixColumn,dottedImage,pullSpinor,spinTranspose,spinorProduct,
    Matrix.conjTranspose_apply,Matrix.transpose_apply,Complex.star_def]
  module

theorem Compose.column_step (c : chargeColumns M A) (r : SL2) (z : Z) (b : V) :
    A r (rayStep M z b) = rayStep M (dottedImage r z) (A r b) := by
  have k := congrArg (A r) (spin_mixed M (bar z) z b)
  rw [map_add,map_smul,column_right c,column_left c,column_left c,column_right c,
    spin_mixed] at k
  exact smul_right_injective V (by norm_num : (2:ℂ) ≠ 0) k.symm

theorem Compose.lab_translation (c : chargeColumns M A) (hz : direction z 0 = 1) (t : ℝ) (b : V) :
    A (labBoost z t) (rayStep M z b) = (Real.exp t : ℂ) • rayStep M z (A (labBoost z t) b) := by
  have h : ∀ y : V, rayStep M ((Real.exp (t/2) : ℂ) • z) y = (Real.exp t : ℂ) • rayStep M z y := by
    intro y
    have e : (Real.exp (t/2) : ℂ) * Real.exp (t/2) = Real.exp t := by
      rw [← Complex.ofReal_mul,← Real.exp_add,add_halves]
    simp only [rayStep,UniformGradient.pz,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,
      Complex.conj_ofReal,LinearMap.add_apply,LinearMap.smul_apply]
    rw [← e]
    module
  rw [column_step c,lab_boost_axis hz,h]

theorem Compose.central_translation (c : chargeColumns M A) (z : Z) (b : V) :
    A spinCenter (rayStep M z b) = rayStep M z (A spinCenter b) := by
  rw [column_step c,central_dotted]
  simp [rayStep,UniformGradient.pz]

#print axioms XuGap.Compose.separated_charges
#print axioms XuGap.Compose.column_left
#print axioms XuGap.Compose.column_right
#print axioms XuGap.Compose.column_step
#print axioms XuGap.Compose.lab_translation
#print axioms XuGap.Compose.central_translation
end XuGap
