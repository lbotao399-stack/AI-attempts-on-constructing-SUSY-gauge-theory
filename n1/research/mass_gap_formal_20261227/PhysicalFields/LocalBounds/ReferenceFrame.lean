import LocalBounds.MiddleSlot
import LocalBounds.FieldBoost
import LocalBounds.RotatedFields
/-! Reference-frame data for one scalar primitive. Pure tensor laws are
only needed for nonzero components on this single vector. The field
rotation, the higher ranges and both boost identities are consequences. -/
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

variable {S : DottedSpin V Z} {b : V}

def Compose.referenceComponents (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (S : DottedSpin V Z) (b : V) : Prop :=
  S.q = M.bar 1 ∧ (∀ r, A r (S.q b) = S.q b) ∧
  (∀ r x, S.casimir (A r x) = A r (S.casimir x)) ∧
  (∀ x, S.first x = S.fundamental x (1,0)) ∧
  (∀ r x y, A r (S.fundamental x y) = S.fundamental x (dottedImage r y)) ∧
  ∀ k, S.component k b ≠ 0 → ∃ J : slotArray (2*k+3) →ₗ[ℂ] V,
    slotTensor A J ∧ S.component k b = J (middleDotted k)

variable (c : chargeColumns M A) (a₀ : referenceComponents M A S b)
    (hz : direction z 0 = 1)

def Compose.referenceFrame (c : chargeColumns M A) (a₀ : referenceComponents M A S b)
    (hz : direction z 0 = 1) : DottedFrame S z (D1.barz M (perp z)) where
  act := (A (spinTurn z (axis_companion hz)).val).toLinearMap
  rotate x := by
    rw [a₀.1]
    exact (c.2 (spinTurn z (axis_companion hz)).val 1 x).trans
      (congrArg (fun u => D1.barz M u (A (spinTurn z (axis_companion hz)).val x))
        (turn_columns (axis_companion hz)).2) |>.symm
  commute := a₀.2.2.1 _
  column x := by
    let r := (spinTurn z (axis_companion hz)).val
    have col : dottedImage r (1,0) = z := (dotted_columns r).1.trans (turn_columns _).1
    change A r (S.first x) = _
    rw [a₀.2.2.2.1,a₀.2.2.2.2.1,col]

include a₀ in
theorem Compose.reference_dotted : dottedCoefficients A S b := by
  intro k hk
  obtain ⟨J,d,e⟩ := a₀.2.2.2.2.2 k hk
  exact ⟨J,d,middleDotted k,e.symm⟩

include a₀ in
theorem Compose.reference_weight (t : ℝ) :
    A (diagonalRapidity t) (S.source b) = (Real.exp (t/2) : ℂ) • S.source b := by
  obtain ⟨l,eq⟩ := S.finite b
  have h : A (diagonalRapidity t) (S.first b) = (Real.exp (t/2) : ℂ) • S.first b := by
    rw [a₀.2.2.2.1,a₀.2.2.2.2.1,(diagonal_columns t).1,map_smul]
  rw [eq,map_add,map_sum,h,smul_add,Finset.smul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  by_cases hk : S.component k b = 0
  · rw [hk,map_zero,smul_zero]
  obtain ⟨J,d,e⟩ := a₀.2.2.2.2.2 k hk
  rw [e,middle_weight d]

include a₀ in
theorem Compose.reference_odd : A spinCenter (S.source b) = -S.source b := by
  obtain ⟨l,eq⟩ := S.finite b
  have h : A spinCenter (S.first b) = -S.first b := by
    rw [a₀.2.2.2.1,a₀.2.2.2.2.1,central_dotted,map_smul,neg_one_smul]
  rw [eq,map_add,map_sum,h,neg_add,← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  by_cases hk : S.component k b = 0
  · rw [hk,map_zero,neg_zero]
  obtain ⟨J,d,e⟩ := a₀.2.2.2.2.2 k hk
  rw [e,odd_tensor d (show Odd (2*k+3) from ⟨k+1,by omega⟩)]

theorem Compose.reference_lab (poly : tensorOrbits A) :
    (fieldBoost c poly hz).Weight (1/2) ((referenceFrame c a₀ hz).Y b) := by
  intro t
  let r := (spinTurn z (axis_companion hz)).val
  change A (labBoost z t) (A r (S.source b)) = (Real.exp (t*(1/2)) : ℂ) • A r (S.source b)
  rw [← LinearEquiv.mul_apply,← map_mul,show labBoost z t * r = r * diagonalRapidity t from
    diagonal_turn hz t,map_mul,LinearEquiv.mul_apply,reference_weight a₀,map_smul,
    show t*(1/2) = t/2 by ring]

theorem Compose.reference_parity (poly : tensorOrbits A) :
    (fieldBoost c poly hz).parity ((referenceFrame c a₀ hz).Y b) =
      -(referenceFrame c a₀ hz).Y b := by
  let r := (spinTurn z (axis_companion hz)).val
  change A spinCenter (A r (S.source b)) = - A r (S.source b)
  rw [← LinearEquiv.mul_apply,← map_mul,← center_commute,map_mul,LinearEquiv.mul_apply,
    reference_odd a₀,map_neg]

#print axioms XuGap.Compose.reference_dotted
#print axioms XuGap.Compose.reference_weight
#print axioms XuGap.Compose.reference_odd
#print axioms XuGap.Compose.reference_lab
#print axioms XuGap.Compose.reference_parity
end XuGap
