import LocalBounds.SlotQuotient
import LocalBounds.MeasuredGap
/-! The uncorrected measured stress and the axial current descend
to the compact quotient at the original normalization. -/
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

theorem Compose.quotient_fz (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (κ : ℝ) (u v : D1.Vec) :
    (compactKernel M encode).mkQ (D1.fzTensor M κ 0 u v) =
      D1.fzTensor (compactMultiplet M encode) κ 0 u v := by
  simp only [D1.fzTensor,D1.mixedCurrent,D1.J,map_add,map_smul,map_sub,map_zero]
  rfl

theorem Compose.quotient_block (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (κ : ℝ) (f : Hook.S) (hf : f ∈ Hook.compactTests) (i j : Fin 4) :
    D1.tested (compactMultiplet M encode) (compactProbe f)
        (D1.cart2 (D1.fzTensor (compactMultiplet M encode) κ 0) i j) =
      D1.tested M (encode f) (D1.cart2 (D1.fzTensor M κ 0) i j) := by
  have e : (compactKernel M encode).mkQ (D1.cart2 (D1.fzTensor M κ 0) i j) =
      D1.cart2 (D1.fzTensor (compactMultiplet M encode) κ 0) i j := by
    simp only [D1.cart2,Cartesian.map_cart,quotient_fz]
  rw [←e,show compactProbe f = ⟨f,hf⟩ from compact_probe_eq ⟨f,hf⟩]
  rfl

theorem Compose.quotient_axial (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (f : Hook.S) (hf : f ∈ Hook.compactTests) (j : Fin 4) :
    D1.tested (compactMultiplet M encode) (compactProbe f)
        (D1.cart (D1.J (compactMultiplet M encode)) j) =
      D1.tested M (encode f) (D1.cart (D1.J M) j) := by
  have e : (compactKernel M encode).mkQ (D1.cart (D1.J M) j) =
      D1.cart (D1.J (compactMultiplet M encode)) j := by
    rw [Cartesian.map_cart]
    rfl
  rw [←e,show compactProbe f = ⟨f,hf⟩ from compact_probe_eq ⟨f,hf⟩]
  rfl

#print axioms XuGap.Compose.quotient_fz
#print axioms XuGap.Compose.quotient_block
#print axioms XuGap.Compose.quotient_axial
end XuGap
