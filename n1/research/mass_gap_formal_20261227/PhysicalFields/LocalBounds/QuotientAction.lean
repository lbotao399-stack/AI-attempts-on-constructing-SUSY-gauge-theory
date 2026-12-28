import LocalBounds.SlotAction
import LocalBounds.SlotQuotient
import LocalBounds.SlotVector
/-! The quotient carries the original joint-domain pullback,
the vector law and the dotted quartic of the same multiplet. -/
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

variable (stable : ∀ r : SL2, ∀ {b}, b ∈ compactKernel M encode →
    A r b ∈ compactKernel M encode)

theorem Compose.quotient_covariant (cov : slotCovariant T M encode A) :
    slotCovariant T (compactMultiplet M encode) compactProbe
      (quotientSpin A (compactKernel M encode) stable) := by
  intro r p a f u v x y hx hy
  obtain ⟨b,rfl⟩ := (compactKernel M encode).mkQ_surjective a
  have h : compactProbe (spinTestFunction r f) = spinCompactTest r f :=
    compact_probe_eq (spinCompactTest r f)
  rw [h,compact_probe_eq,quotient_spin_apply,compact_apply,compact_apply]
  exact cov r p b f u v x y hx hy

theorem Compose.quotient_fixed (scalar : ∀ r, A r M.X = M.X) (r : SL2) :
    quotientSpin A (compactKernel M encode) stable r (compactMultiplet M encode).X =
      (compactMultiplet M encode).X := by
  change (compactKernel M encode).mkQ (A r M.X) = (compactKernel M encode).mkQ M.X
  rw [scalar]

theorem Compose.quotient_current
    (vector : ∀ r i j, A r (M.J i j) =
      D1.mix (matrixColumn r i) (D1.jz M (bar (matrixColumn r j))))
    (r : SL2) (i j : Fin 2) :
    quotientSpin A (compactKernel M encode) stable r ((compactMultiplet M encode).J i j) =
      D1.mix (matrixColumn r i) (D1.jz (compactMultiplet M encode) (bar (matrixColumn r j))) := by
  change (compactKernel M encode).mkQ (A r (M.J i j)) = _
  rw [vector]
  simp only [D1.mix,D1.jz,map_add,map_smul]
  rfl

theorem Compose.quotient_quartic
    (quartic : ∀ r z, A r (B (fourDotted z)) = B (fourDotted (dottedImage r z)))
    (r : SL2) (z : Z) :
    quotientSpin A (compactKernel M encode) stable r
      (((compactKernel M encode).mkQ.comp B) (fourDotted z)) =
      ((compactKernel M encode).mkQ.comp B) (fourDotted (dottedImage r z)) := by
  rw [LinearMap.comp_apply,quotient_spin_apply,quartic]
  rfl

#print axioms XuGap.Compose.quotient_covariant
#print axioms XuGap.Compose.quotient_fixed
#print axioms XuGap.Compose.quotient_current
#print axioms XuGap.Compose.quotient_quartic
end XuGap
