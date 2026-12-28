import LocalBounds.MatrixTail
/-! Identify bilateral restoration by matrix elements on the
smooth core. This uses symmetry of the given Hamiltonian there.
No commutation of arbitrary closed extensions is needed. -/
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

theorem Compose.core_power_pair (s : Sector D) (n : ℕ) :
    CoreAdjoint ((1 + s.energy)^n) ((1 + s.energy)^n) := by
  induction n with
  | zero => rw [pow_zero]; intro u v; rfl
  | succ n ih =>
    have h : CoreAdjoint (1 + s.energy) (1 + s.energy) := by
      intro u v
      rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,
        Module.End.one_apply,Module.End.one_apply,s.symmetry]
    have e := h.mul ih
    rwa [← pow_succ',← pow_succ] at e

theorem Compose.energy_band_pair (s : Sector D) (he : 0 ≤ e) (n : ℕ) (u v : H) :
    ⟪energyBand s n e u,v⟫_ℂ = ⟪u,energyBand s n e v⟫_ℂ := by
  obtain ⟨hu,fu⟩ := energy_band_core s he n u
  obtain ⟨hv,fv⟩ := energy_band_core s he n v
  rw [hu,hv,← fu,s.cut.hermitian e he,← fv,← s.cut.hermitian e he u]
  exact core_power_pair s n (s.cut.core he u) (s.cut.core he v)

def Compose.graphValue (s : Sector D) (n : ℕ) (A : Op H) (u v : D) : ℂ :=
  ⟪(((1+s.energy)^n) u : H),A (((1+s.energy)^n) v : H)⟫_ℂ

theorem Compose.restore_matrix (s : Sector D) (he : 0 ≤ e) (n : ℕ) (A : Op H) (u v : H) :
    ⟪u,restoreBand s n e A v⟫_ℂ = graphValue s n A (s.cut.core he u) (s.cut.core he v) := by
  change ⟪u,energyBand s n e (A (energyBand s n e v))⟫_ℂ = _
  rw [← energy_band_pair s he,(energy_band_core s he n u).1,(energy_band_core s he n v).1]
  rfl

theorem Compose.restore_from_core {W : ℕ → Ops D} {A X : H →L[ℂ] H} {n : ℕ}
    (h : ∀ u v : D, Tendsto (fun k => ⟪u,(W k).act v⟫_ℂ) atTop (𝓝 (graphValue s n A u v)))
    (he : 0 < e) (lim : Tendsto (fun k => cutAt s e (W k)) atTop (𝓝 X)) :
    restoreBand s n e A = X := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [restore_matrix s he.le]
  have hc : Continuous (fun a : H →L[ℂ] H => ⟪u,a v⟫_ℂ) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  refine tendsto_nhds_unique (h _ _) (((hc.tendsto X).comp lim).congr fun k => ?_)
  exact word_matrix s he _ _ _

#print axioms XuGap.Compose.core_power_pair
#print axioms XuGap.Compose.energy_band_pair
#print axioms XuGap.Compose.restore_matrix
#print axioms XuGap.Compose.restore_from_core
end XuGap
