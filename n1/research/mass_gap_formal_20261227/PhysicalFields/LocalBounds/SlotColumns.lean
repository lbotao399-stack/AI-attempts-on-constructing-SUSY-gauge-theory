import LocalBounds.SlotFields
/-! For fields separated by compact tests, no separate rotation
hypothesis on Q or its conjugate is needed. -/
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

def Compose.slotBasis (j : Fin 2) : Z := if j = 0 then (1,0) else (0,1)

theorem Compose.slot_column (r : SL2) (j : Fin 2) :
    dottedImage r (slotBasis j) = bar (matrixColumn r j) := by
  fin_cases j <;>
    simp [slotBasis,dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def,bar,matrixColumn]

theorem Compose.slot_basis_charge (M : PointMultiplet q.physical V τ) (j : Fin 2) :
    leftCharge M (slotBasis j) = M.Q j ∧ D1.barz M (slotBasis j) = M.bar j := by
  fin_cases j <;> simp [slotBasis,leftCharge,D1.mix,bar,D1.barz]

theorem Compose.slot_left (sample : sampleLabels M encode label)
    (cov : slotCovariant T M encode A) (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (sep : compactKernel M encode = ⊥) (r : SL2) (i : Fin 2) (b : V) :
    A r (M.Q i b) = D1.mix (matrixColumn r i) M.Q (A r b) := by
  have e := slot_left_mod sample cov law unit mul strong motion r (slotBasis i) b
  rw [sep,Submodule.mem_bot,sub_eq_zero,(slot_basis_charge M i).1,slot_column] at e
  simpa only [leftCharge,bar,starRingEnd_self_apply,Prod.mk.eta] using e

theorem Compose.slot_right (sample : sampleLabels M encode label)
    (cov : slotCovariant T M encode A) (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (sep : compactKernel M encode = ⊥) (r : SL2) (j : Fin 2) (b : V) :
    A r (M.bar j b) = D1.barz M (bar (matrixColumn r j)) (A r b) := by
  have e := slot_right_mod sample cov law unit mul strong motion r (slotBasis j) b
  rwa [sep,Submodule.mem_bot,sub_eq_zero,(slot_basis_charge M j).2,slot_column] at e

#print axioms XuGap.Compose.slot_column
#print axioms XuGap.Compose.slot_basis_charge
#print axioms XuGap.Compose.slot_left
#print axioms XuGap.Compose.slot_right
end XuGap
