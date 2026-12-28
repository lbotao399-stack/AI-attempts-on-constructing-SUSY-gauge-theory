import LocalBounds.CurrentLabels
import LocalBounds.WeakStress
/-! One ordinary-charge normalization on the unmodified family.
The measured operator is a compact smear of the recovered stress
itself. No dual index or extension outside compact tests occurs. -/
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
variable {φ : Fields m hookTests Λ} {κ : ℝ}

def Compose.chargeWindow (R : ℝ) : hookTests.compact :=
  ⟨Hook.χ (max 1 R) * wardTest 1 one_pos,ward_compact one_pos (le_max_left 1 R)⟩

def Compose.sampleCharge (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (κ : ℝ) (R : ℝ) (j : Fin 4) : Module.End ℂ D :=
  M.smear (encode (chargeWindow R)) false (stressSlot M κ j 0)

def Compose.sampleStressLaw (φ : Fields m hookTests Λ) (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (κ : ℝ) : Prop :=
  ∀ j a f u v, Tendsto
    (fun R : ℝ => ⟪(φ.word u).act s.Ω,
      Hook.bracket (φ.smear a f) (sampleCharge M encode κ R j) ((φ.word v).act s.Ω)⟫_ℂ)
    atTop (𝓝 (wordPair φ (Hook.bracket (φ.generator a f) (g.π j)) u v))

theorem Compose.charge_window_read (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (κ : ℝ) (j : Fin 4) {R : ℝ} (hR : 1 ≤ R) :
    (stressCut (sampledCurrents reg loc h κ) R j).act = sampleCharge M encode κ R j := by
  unfold stressCut sampleCharge chargeWindow
  simp only [max_eq_right hR]
  exact measured_label loc h false (stressSlot M κ j 0) _ (ward_compact one_pos hR)

theorem Compose.sample_stress_iff (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (κ : ℝ) :
    sampleStressLaw (F.build g q.positive hookTests loc) M encode κ ↔
      weakStress (sampledCurrents reg loc h κ) g := by
  have eq (j : Fin 4) (a : Λ) (f : hookTests.compact) (u v : List (Λ × hookTests.compact)) :
      let φ := F.build g q.positive hookTests loc
      let φ' := (realFamily F).build g q.positive hookTests (real_local (q:=q) loc)
      (fun R : ℝ => ⟪(φ.word u).act s.Ω,
        Hook.bracket (φ.smear a f) (sampleCharge M encode κ R j) ((φ.word v).act s.Ω)⟫_ℂ)
      =ᶠ[atTop] (fun R : ℝ => wordPair φ'
        (Hook.bracket (φ'.generator a f) (stressCut (sampledCurrents reg loc h κ) R j)) u v) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    rw [←charge_window_read reg loc h κ j hR]
    rfl
  exact ⟨fun w j a f u v => (w j a f u v).congr' (eq j a f u v),
    fun w j a f u v => (w j a f u v).congr' (eq j a f u v).symm⟩

#print axioms XuGap.Compose.charge_window_read
#print axioms XuGap.Compose.sample_stress_iff
end XuGap
