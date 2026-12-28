import LocalBounds.OriginForm
/-! Recover the linear band map from the real test family. Only finite
linear combinations of the original smearings are used. Coefficients
depend on the field and are fixed for all tests and all energy cuts. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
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
local notation "OpH" => H →L[ℂ] H


variable {φ : Fields m hookTests Λ}
    {A B : hookTests.compact → Module.End ℂ D} {X Y : H →L[ℂ] H}

def Compose.compactSpan (φ : Fields m hookTests Λ) :
    Submodule ℂ (hookTests.compact → Module.End ℂ D) :=
  Submodule.span ℂ (Set.range fun i => fun f : hookTests.compact => φ.smear i f)

def Compose.testFamily (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) :
    V →ₗ[ℂ] (hookTests.compact → Module.End ℂ D) where
  toFun x f := PhysicalHook.test M (encode f) x
  map_add' x y := by funext f; exact map_add (PhysicalHook.test M _) _ _
  map_smul' c x := by funext f; exact map_smul (PhysicalHook.test M _) _ _

def Compose.physicalSmears (φ : Fields m hookTests Λ) (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) : Prop :=
  ∀ x, testFamily M encode x ∈ compactSpan φ

theorem Compose.span_entry (he : 0 < e) (h : A ∈ compactSpan φ) :
    ∃ X, testEntry m he A X := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,entry_label φ he i⟩
  | zero =>
    refine ⟨0,?_⟩
    intro f u v
    simp
  | add A B _ _ ih ik =>
    obtain ⟨X,hX⟩ := ih
    obtain ⟨Y,hY⟩ := ik
    exact ⟨_,entry_add hX hY⟩
  | smul c A _ ih =>
    obtain ⟨X,hX⟩ := ih
    exact ⟨_,entry_smul hX c⟩

def Compose.bandFromTests (h : physicalSmears φ M encode) (he : 0 < e) :
    V →ₗ[ℂ] Op H where
  toFun x := (span_entry he (h x)).choose
  map_add' x y := by
    apply entry_unique (span_entry he (h (x+y))).choose_spec
    rw [map_add]
    exact entry_add (span_entry he (h x)).choose_spec (span_entry he (h y)).choose_spec
  map_smul' c x := by
    apply entry_unique (span_entry he (h (c • x))).choose_spec
    rw [map_smul]
    exact entry_smul (span_entry he (h x)).choose_spec c

def Compose.readFromTests (h : physicalSmears φ M encode) (e : ℝ) : V →ₗ[ℂ] Op H :=
  if he : 0 < e then bandFromTests h he else 0

theorem Compose.read_entry (h : physicalSmears φ M encode) (he : 0 < e) (x : V) :
    testEntry m he (testFamily M encode x) (readFromTests h e x) := by
  rw [readFromTests,dif_pos he]
  exact (span_entry he (h x)).choose_spec

theorem Compose.read_determined (h : physicalSmears φ M encode) (he : 0 < e) (x : V)
    (i : Λ) (c : ℂ) (hi : ∀ f : hookTests.compact,
      D1.tested M (encode f) x = c • φ.smear i f) :
    readFromTests h e x = c • (φ.point i).block e := by
  apply entry_unique (read_entry h he x)
  rw [show testFamily M encode x = c • (fun f : hookTests.compact => φ.smear i f)
    from funext hi]
  exact entry_smul (entry_label φ he i) c

#print axioms XuGap.Compose.span_entry
#print axioms XuGap.Compose.read_entry
#print axioms XuGap.Compose.read_determined
end XuGap
