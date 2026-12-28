import XuGap.FixedPrimitive
import XuGap.ShellQuotient

/-!
# Derivative of a finite sum of higher spin components
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}

def JointSpectrum.nullDerivative (S : JointSpectrum H) (u : WeylPair) :
    (ℝ → H →L[ℂ] H) →ₗ[ℂ] (ℝ → H →L[ℂ] H) where
  toFun D E := S.rayAct u E (D E)
  map_add' := by intros; funext; simp only [Pi.add_apply,map_add]
  map_smul' := by intros; funext; simp only [Pi.smul_apply,RingHom.id_apply,map_smul]

def oddPrimitives (X : ContinuumSector S L ι) :
    Submodule ℂ (ℝ → H →L[ℂ] H) :=
  Submodule.span ℂ { D | Nonempty (OddPrimitive X D) }

variable {χ : CompactTransfer} {s : ℝ}

theorem oddPrimitives.shell (A : CapLift X.action)
    (p : TransferPatch χ (spinRay u) R) (h : D ∈ oddPrimitives X) :
    ShellEstimate S.interior (X.fields.vacuum : H) s (7/2) (5/2)
      (X.shell.read χ.test (S.nullDerivative u D)) := by
  let U := shellErrors S.interior (X.fields.vacuum : H) s (7/2) (5/2)
  have k : oddPrimitives X ≤ U.comap ((X.shell.read χ.test).comp (S.nullDerivative u)) := by
    apply Submodule.span_le.mpr
    intro Y hy
    obtain ⟨a⟩ := hy
    exact a.derivative A p
  exact k h

#print axioms XuGap.oddPrimitives.shell

end XuGap
