import LocalBounds.FrameLabels
import LocalBounds.SplitStart
/-! Two basis directions suffice for the odd segment. All three
insertions are read from the same point fields with the same time
test at each index. No additivity of the label function is assumed. -/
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

variable {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}

theorem Compose.spin_pair_basis (z : Z) :
    z = z.1 • UniformGradient.north + z.2 • UniformGradient.south := by
  ext <;> simp [UniformGradient.north,UniformGradient.south]

theorem Compose.offset_basis (M : PointMultiplet q.physical V τ) (z : Z) (x : Spacetime) :
    offsetVector M z x = z.1 • offsetVector M UniformGradient.north x +
      z.2 • offsetVector M UniformGradient.south x := by
  conv_lhs => rw [spin_pair_basis z]
  simp only [offsetVector,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add]
  abel

def Compose.radialOffset (M : PointMultiplet q.physical V τ) (label : Bool → V → Λ)
    (w : Momentum) (z : Z) (j : ℕ) (r : ℝ) : Ops D :=
  siteRead g q.positive (F.point (label true (offsetVector M z (coordinates w)))) j
    (coordinates (r • w))

theorem Compose.offset_line_basis (h : sampleLabels M encode label)
    (w : Momentum) (z : Z) (j : ℕ) (r : ℝ) :
    radialOffset M label w z j r =
      z.1 • radialOffset M label w UniformGradient.north j r +
      z.2 • radialOffset M label w UniformGradient.south j r := by
  have lift (b : Z) := lift_point g q.positive hookTests F
    (label true (offsetVector M b (coordinates w)))
  refine lift_eq (lift z) (lift_add (lift_smul (lift UniformGradient.north) z.1)
    (lift_smul (lift UniformGradient.south) z.2)) ?_ (coordinates (r • w)) (siteTest j)
  intro f
  apply Subtype.ext
  change (F.read g q.positive hookTests _ f).act =
    z.1 • (F.read g q.positive hookTests _ f).act + z.2 • (F.read g q.positive hookTests _ f).act
  rw [(h true _).2 f,(h true _).2 f,(h true _).2 f,offset_basis M z,map_add,map_smul,map_smul]

def Compose.radialScalar (q : Charges g F.grade) (i : Λ)
    (w : Momentum) (v : ℂ) (j : ℕ) (r : ℝ) : Ops D :=
  siteRead g q.positive (F.point i) j (coordinates (r • w)) + v • 1

def Compose.offsetPair (M : PointMultiplet q.physical V τ) (label : Bool → V → Λ) (i : Λ)
    (w : Momentum) (v : ℂ) (z : Z) (e t : ℝ) (j : ℕ) : Op H :=
  let r := halfDistance (-t)
  halfDistance (-t) • cutAt s e
    (radialOffset M label w z j r * radialScalar q i w v j (-r) -
      radialScalar q i w v j r * radialOffset M label w z j (-r))

theorem Compose.offset_pair_basis (h : sampleLabels M encode label)
    (i : Λ) (w : Momentum) (v : ℂ) (z : Z) (e t : ℝ) (j : ℕ) :
    offsetPair M label i w v z e t j =
      z.1 • offsetPair M label i w v UniformGradient.north e t j +
      z.2 • offsetPair M label i w v UniformGradient.south e t j := by
  have alg {E : Type} [Ring E] [Algebra ℂ E] (L : E →ₗ[ℂ] Op H) (x y a b u v : E) :
      halfDistance (-t) • L ((z.1 • x + z.2 • y) * v - u * (z.1 • a + z.2 • b)) =
        z.1 • halfDistance (-t) • L (x * v - u * a) +
        z.2 • halfDistance (-t) • L (y * v - u * b) := by
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_sub,map_add,map_smul,
      smul_add,smul_sub,smul_comm (halfDistance (-t)) z.1,smul_comm (halfDistance (-t)) z.2]
    abel
  unfold offsetPair
  dsimp only
  rw [offset_line_basis h w z,offset_line_basis h w z]
  exact alg (cutAt s e) _ _ _ _ _ _

#print axioms XuGap.Compose.spin_pair_basis
#print axioms XuGap.Compose.offset_basis
#print axioms XuGap.Compose.offset_line_basis
#print axioms XuGap.Compose.offset_pair_basis
end XuGap
