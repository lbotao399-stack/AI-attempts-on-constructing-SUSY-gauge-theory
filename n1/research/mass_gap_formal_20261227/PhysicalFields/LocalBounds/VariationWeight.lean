import LocalBounds.PointVariation
import LocalBounds.PointWeight

/-!
Boost weights add under an actual variation on the common domain.
The coefficient on the first argument must be conjugated. Its
reality follows from the normalization of the boost parameter.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (Point)
variable {z : Z} {W : ℕ → Ops D} {M : ℝ} {N : ℕ}


variable {U : Spatial → ℝ → H ≃ₗᵢ[ℂ] H} {n : Spatial} {j k : ℝ}

def Compose.actionWeight (U : Spatial → ℝ → H ≃ₗᵢ[ℂ] H) (n : Spatial) (k : ℝ)
    (Q : Module.End ℂ D) : Prop :=
  ∀ e ∈ Ioc (0:ℝ) 1, ∀ u u' : D, U n e u = (u':H) →
    U n e (Q u) = packetWeight k e • (Q u' : H)

theorem Compose.packet_add (j k e : ℝ) :
    packetWeight (j+k) e = packetWeight j e * packetWeight k e := by
  rw [packetWeight,packetWeight,packetWeight,mul_add,neg_add,Real.exp_add,Complex.ofReal_mul]

theorem Compose.variation_weight {A B : Point s} {Q R : Module.End ℂ D}
    (h : formVariation A B Q R) (wa : pointWeight U n j A)
    (hq : actionWeight U n k Q) (hr : actionWeight U n k R) :
    pointWeight U n (j+k) B := by
  intro e he u v x y hu hv
  have a := wa e he (R u) v (packetWeight k e • R x) y (hr e he u x hu) hv
  have b := wa e he u (Q v) x (packetWeight k e • Q y) hu (hq e he v y hv)
  rw [h,h,a,b,packet_add,map_smulₛₗ,weight_conjugate,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

#print axioms XuGap.Compose.packet_add
#print axioms XuGap.Compose.variation_weight
end XuGap
