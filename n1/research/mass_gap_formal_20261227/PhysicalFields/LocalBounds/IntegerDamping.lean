import LocalBounds.IntegerShell
import LocalBounds.Subband
/-! A single weighted operator restores every cut. There is no
choice of an unrelated operator for different energy bands. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}

variable {W : ℕ → Ops D}

theorem Compose.integer_weighted_pair (lim : integerLimit s W X) (bnd : integerBound X M n)
    (he : 0 ≤ e) {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    Tendsto (fun i => ⟪u,(W i).act v⟫_ℂ) atTop
      (𝓝 ⟪energyWeight s (n+3) u,integerTable s n X (energyWeight s (n+3) v)⟫_ℂ) := by
  obtain ⟨i,hi,hj⟩ := ((s.trunc_fixed he hu).and (s.trunc_fixed he hv)).exists
  rw [← hi,← hj]
  simp only [Sector.trunc,map_sum,sum_inner,inner_sum]
  refine tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => ?_
  exact integer_shell_limit lim bnd (s.part_mem _ _) (s.part_mem _ _)

def Compose.shellDamping (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re) (n : ℕ) :
    (OpH) →L[ℂ] (OpH) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (ContinuousLinearMap.adjoint (graphDamping pos n))
    (graphDamping pos n)

theorem Compose.shell_damping_matrix (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (n : ℕ) (B : OpH) (u v : D) :
    graphValue s n (shellDamping pos n B) u v = ⟪energyWeight s n u,B (energyWeight s n v)⟫_ℂ := by
  change ⟪graphPower s n u,ContinuousLinearMap.adjoint (graphDamping pos n)
    (B (graphDamping pos n (graphPower s n v)))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,graph_damping_apply,graph_damping_apply]

theorem Compose.integer_graph_pair (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (lim : integerLimit s W X) (bnd : integerBound X M n) (he : 0 ≤ e) (u v : H) :
    Tendsto (fun i => ⟪s.cut.core he u,(W i).act (s.cut.core he v)⟫_ℂ) atTop
      (𝓝 (graphValue s (n+3) (shellDamping pos (n+3) (integerTable s n X))
        (s.cut.core he u) (s.cut.core he v))) := by
  rw [shell_damping_matrix]
  exact integer_weighted_pair lim bnd he (s.cut.core_fixed he u) (s.cut.core_fixed he v)

theorem Compose.integer_damped (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    {R : ℝ → ℕ → Ops D} {B : ℝ → ℕ → H →L[ℂ] H}
    (lim : ∀ t, 0 ≤ t → integerLimit s (R t) (B t))
    (bnd : ∀ t, 0 ≤ t → ∃ M, integerBound (B t) M n) :
    integerRestored s R (n+3) (fun t => shellDamping pos (n+3) (integerTable s n (B t))) := by
  intro k t ht u v
  obtain ⟨M,h⟩ := bnd t ht
  exact integer_graph_pair pos (lim t ht) h (by positivity) u v

#print axioms XuGap.Compose.integer_weighted_pair
#print axioms XuGap.Compose.shell_damping_matrix
#print axioms XuGap.Compose.integer_graph_pair
#print axioms XuGap.Compose.integer_damped
end XuGap
