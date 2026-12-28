import LocalBounds.CurrentSlots
import LocalBounds.RegularCanonical
import LocalBounds.ParitySamples
/-! Both physical currents are now fixed from the same parity samples.
Dual normalization only affects labels of fields already symmetric. -/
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

theorem Compose.measured_label (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (p : Bool) (b : V)
    (f : Hook.S) (hf : f ∈ Hook.compactTests) :
    (((realFamily F).build g q.positive hookTests (real_local (q:=q) loc)).read
      (label p b) f).act = M.smear (encode f) p b := by
  rw [Fields.read_eq _ _ (show f ∈ hookTests.compact from hf)]
  exact (h p b).2 ⟨f,hf⟩

def Compose.sampledCurrents (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (κ : ℝ) :
    Currents ((realFamily F).build g q.positive hookTests (real_local (q:=q) loc)) where
  stress i j := label false (stressSlot M κ i j)
  axial j := label false (axialSlot M j)
  realT i j := by
    apply fixed_real (F:=F)
    apply (symmetric_iff (q:=q) reg loc _).mpr
    intro f
    rw [(h false _).2 f]
    exact stress_slot_real M κ (encode f) i j
  realJ j := by
    apply fixed_real (F:=F)
    apply (symmetric_iff (q:=q) reg loc _).mpr
    intro f
    rw [(h false _).2 f]
    exact axial_slot_real M (encode f) j
  evenT i j := (h false _).1
  evenJ j := (h false _).1

theorem Compose.measured_stress (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (κ : ℝ) (f : Hook.S) (hf : f ∈ Hook.compactTests)
    (i j : Fin 4) :
    D1.tested M (encode f) (D1.cart2 (D1.fzTensor M κ 0) i j) =
      StressTrace.mixed (fun a b => ((sampledCurrents reg loc h κ).T a b f).act) i j := by
  have read : (fun a b => ((sampledCurrents reg loc h κ).T a b f).act) =
      fun a b => M.smear (encode f) false (stressSlot M κ a b) :=
    funext fun a => funext fun b => measured_label loc h false _ f hf
  rw [read]
  exact stress_slot_measure M κ (encode f) i j

theorem Compose.measured_axial (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (κ : ℝ) (f : Hook.S) (hf : f ∈ Hook.compactTests) (j : Fin 4) :
    D1.tested M (encode f) (D1.cart (D1.J M) j) =
      Hook.sg j • ((sampledCurrents reg loc h κ).J j f).act := by
  have read : ((sampledCurrents reg loc h κ).J j f).act =
      M.smear (encode f) false (axialSlot M j) := measured_label loc h false _ f hf
  rw [read]
  exact axial_slot_measure M (encode f) j

#print axioms XuGap.Compose.measured_label
#print axioms XuGap.Compose.measured_stress
#print axioms XuGap.Compose.measured_axial
end XuGap
