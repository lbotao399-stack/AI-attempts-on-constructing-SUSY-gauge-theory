import LocalBounds.FrameSecond
import LocalBounds.SpinRotation
import LocalBounds.Projection
/-!
# Rotating the point multiplet, before smearing

The group acts on the undotted column in the fundamental representation
and on the dotted column in its conjugate. The application to the curl
uses only tensor covariance of J, the dotted action and translations.
There is no covariance assumption on the curl or the primitive.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type} [AddCommGroup V] [Module ℂ V] (M : PointMultiplet S V τ)
    {z p : Z}
local notation "EndD" => Module.End ℂ D
open scoped Matrix MatrixGroups

def Compose.spinColumn (r : SU2) (i : Fin 2) : Z :=
  ((r.val : Mat2) 0 i,(r.val : Mat2) 1 i)

theorem Compose.column_det (r : SU2) :
    det (spinColumn r 0) (spinColumn r 1) = 1 := by
  have h : (r.val : Mat2).det = 1 := r.val.property
  rw [Matrix.det_fin_two] at h
  simpa only [det,spinColumn,mul_comm] using h

def Compose.spinTurn (z : Z) (hz : det z (perp z) = 1) : SU2 := by
  let A : Mat2 := !![conj z.1,-z.2;conj z.2,z.1]
  have hd : A.det = 1 := by
    rw [Matrix.det_fin_two]
    change conj z.1 * z.1 - (-z.2) * conj z.2 = 1
    unfold det perp at hz
    dsimp only at hz
    linear_combination hz
  let G : SL2 := ⟨A,hd⟩
  have hu : G ∈ rotationGroup := by
    change (G : Mat2)ᴴ = ↑(G⁻¹ : SL2)
    rw [Matrix.SpecialLinearGroup.coe_inv]
    change Aᴴ = A.adjugate
    rw [Matrix.adjugate_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.conjTranspose_apply,Complex.star_def]
  exact ⟨G,hu⟩

theorem Compose.turn_columns (hz : det z (perp z) = 1) :
    bar (spinColumn (spinTurn z hz) 0) = z ∧
    bar (spinColumn (spinTurn z hz) 1) = perp z := by
  change (conj (conj z.1),conj (conj z.2)) = z ∧ (conj (-z.2),conj z.1) = perp z
  simp [perp]

def Compose.pointRotations (R : SU2 →* (V ≃ₗ[ℂ] V)) : Prop :=
  (∀ r i j, R r (M.J i j) =
    D1.mix (spinColumn r i) (D1.jz M (bar (spinColumn r j)))) ∧
  (∀ r i X, R r (M.bar i X) = D1.barz M (bar (spinColumn r i)) (R r X)) ∧
  (∀ r i j X, R r (M.deriv i j X) =
    D1.mix (spinColumn r i) (D1.pz M (bar (spinColumn r j))) (R r X))

theorem Compose.wedge_contraction (u v : Z) (A : Fin 2 → Module.End ℂ V)
    (B : Module.End ℂ V) (J : Fin 2 → V) :
    D1.mix v A (B (D1.mix u J)) - D1.mix u A (B (D1.mix v J)) =
      det u v • (A 1 (B (J 0)) - A 0 (B (J 1))) := by
  simp only [D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,det]
  module

theorem Compose.rotated_curl {R : SU2 →* (V ≃ₗ[ℂ] V)} (h : pointRotations M R) (r : SU2) :
    D1.curl M (bar (spinColumn r 0)) =
      D1.barz M (bar (spinColumn r 1)) ((-2 * M.cX) • R r M.Bstar) := by
  have k := congrArg (R r) M.curl_eq
  rw [map_sub,h.2.2,h.2.2,h.2.1,h.2.1,h.1,h.1,h.2.1,map_smul,
      wedge_contraction,column_det,one_smul] at k
  exact k

theorem Compose.turn_curl {R : SU2 →* (V ≃ₗ[ℂ] V)} (h : pointRotations M R)
    (hz : det z (perp z) = 1) :
    D1.curl M z = D1.barz M (perp z) ((-2 * M.cX) • R (spinTurn z hz) M.Bstar) := by
  have k := rotated_curl M h (spinTurn z hz)
  rw [(turn_columns hz).1,(turn_columns hz).2] at k
  exact k

#print axioms XuGap.Compose.column_det
#print axioms XuGap.Compose.turn_columns
#print axioms XuGap.Compose.wedge_contraction
#print axioms XuGap.Compose.rotated_curl
#print axioms XuGap.Compose.turn_curl
end XuGap
