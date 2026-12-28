import LocalBounds.ComplexAxis
import LocalBounds.ReferenceFrame
/-! The submodule seen as conjugate-holomorphic at zero by every
algebraic functional. All dotted ranges and the transported reference
primitive belong to it without completing the field space. -/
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

def Compose.rightObserved (A : SL2 →* (V ≃ₗ[ℂ] V)) : Submodule ℂ V where
  carrier := {x | ∀ l : V →ₗ[ℂ] ℂ, DifferentiableAt ℂ
    (fun u => l (A (complexAxis (conj u)) x)) 0}
  zero_mem' := by
    intro l
    simp only [map_zero]
    exact differentiableAt_const _
  add_mem' := by
    intro x y hx hy l
    simp only [map_add]
    exact (hx l).add (hy l)
  smul_mem' := by
    intro r x hx l
    simp only [map_smul,smul_eq_mul]
    exact (hx l).const_mul _

theorem Compose.observed_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (l : E →ₗ[ℂ] ℂ) {f : ℂ → E} (df : DifferentiableAt ℂ f 0) :
    DifferentiableAt ℂ (fun u => l (f u)) 0 :=
  l.toContinuousLinearMap.differentiableAt.comp 0 df

theorem Compose.axis_polynomial (k : ℕ) (y : Z) :
    DifferentiableAt ℂ (fun u => slotPower k (axisPair u y)) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  have h := axis_pair_diff y
  exact (h.fst.pow _).mul (h.snd.pow _)

theorem Compose.observed_slots {k : ℕ} {J : slotArray k →ₗ[ℂ] V}
    (h : slotTensor A J) (hx : x ∈ LinearMap.range J) : x ∈ rightObserved A := by
  obtain ⟨y,rfl⟩ := hx
  refine slot_power_span k Set.univ isOpen_univ Set.univ_nonempty J (rightObserved A) ?_ y
  intro c _ l
  simp only [h _ _,complex_axis_dotted,starRingEnd_self_apply]
  exact observed_finite (l.comp J) (axis_polynomial k (1,conj c))

theorem Compose.observed_frame {S : DottedSpin V Z} {b : V}
    (c : chargeColumns M A) (a₀ : referenceComponents M A S b)
    (hz : direction z 0 = 1) : (referenceFrame c a₀ hz).Y b ∈ rightObserved A := by
  obtain ⟨l,eq⟩ := S.finite b
  rw [DottedFrame.Y,eq,map_add,(referenceFrame c a₀ hz).column,map_sum]
  apply Submodule.add_mem
  · intro J
    simp only [a₀.2.2.2.2.1,complex_axis_dotted,starRingEnd_self_apply]
    exact observed_finite (J.comp (S.fundamental b)) (axis_pair_diff z)
  apply Submodule.sum_mem
  intro i _
  by_cases he : S.component i b = 0
  · rw [he,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨J,h,hx⟩ := reference_dotted a₀ i he
  exact observed_slots h (slot_orbit_range h (spinTurn z (axis_companion hz)).val hx)

#print axioms XuGap.Compose.observed_finite
#print axioms XuGap.Compose.axis_polynomial
#print axioms XuGap.Compose.observed_slots
#print axioms XuGap.Compose.observed_frame
end XuGap
