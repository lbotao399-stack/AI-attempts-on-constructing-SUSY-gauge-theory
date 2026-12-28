import LocalBounds.BoostDomain
import LocalBounds.VariationWeight

/-!
Transport the adjoint weight on the actual common domain, using
density and the reality of the coefficient. No independent
covariance input for the conjugate charge is required.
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


theorem Compose.adjoint_weight (s : Sector D) {U : Spatial → ℝ → H ≃ₗᵢ[ℂ] H}
    {n : Spatial} {k : ℝ} (Q : Ops D)
    (hd : ∀ e ∈ Ioc (0:ℝ) 1, ∀ v : D, U n e v ∈ D)
    (h : actionWeight U n k Q.act) : actionWeight U n k Q.dagger.act := by
  intro e he u u' eu
  let V := U n e
  have pair (v : D) :
      ⟪V v,V (Q.dagger.act u)⟫_ℂ = ⟪V v,packetWeight k e • (Q.dagger.act u' : H)⟫_ℂ := by
    let v' : D := ⟨V v,hd e he v⟩
    have q : V (Q.act v) = packetWeight k e • (Q.act v' : H) := h e he v v' rfl
    have hu : V u = (u':H) := eu
    calc
      _ = ⟪v,Q.dagger.act u⟫_ℂ := V.inner_map_map _ _
      _ = ⟪Q.act v,u⟫_ℂ := (Q.pair v u).symm
      _ = ⟪V (Q.act v),V u⟫_ℂ := (V.inner_map_map _ _).symm
      _ = _ := by
        rw [q,hu,inner_smul_left,weight_conjugate,inner_smul_right]
        exact congrArg (packetWeight k e * ·) (Q.pair v' u')
  apply ext_inner_left ℂ
  intro x
  obtain ⟨v,rfl⟩ := V.surjective x
  have hv := (V.continuous.tendsto _).comp (s.exhaust v)
  refine tendsto_nhds_unique (hv.inner (𝕜:=ℂ) tendsto_const_nhds)
    ((hv.inner (𝕜:=ℂ) tendsto_const_nhds).congr' ?_)
  exact Eventually.of_forall fun i => (pair (s.cut.core (Nat.cast_nonneg i) v)).symm

#print axioms XuGap.Compose.adjoint_weight
end XuGap
