import WilsonResidual
import OddGateway

/-! Reduction of the smooth input to compactness, Wilson test vectors and
the size of the annihilator of the limiting tests. All three are hypotheses. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def PrecompactZero (l : Label) (α : Axis → ℝ) (c : Slot)
    (J : ∀ N : Side, lineSpace N →ₗ[ℂ] H) : Prop :=
  ZeroCompact l α c J ⊤

/-- Tests can already include the factor N. Only the unpolarized Wilson
matrix and its square defect occur in these two limits. -/
def WilsonTests (l : Label) (α : Axis → ℝ) (c : Slot)
    (J : ∀ N : Side, lineSpace N →ₗ[ℂ] H) (T : Submodule ℂ H) : Prop :=
  ∀ (N : ℕ → Side), Tendsto (fun j => (N j).val) atTop atTop →
    (∀ j, Even (N j).val) → (∀ j, 20 ≤ (N j).val) →
    ∀ w ∈ T, ∃ f : ∀ j, lineSpace (N j),
      let W := fun j => lineFrame (N:=N j) (angle l α) c
      Tendsto (fun j => J (N j) ((1 + star (W j).H0) *ᵥ f j)) atTop (𝓝 w) ∧
      Tendsto (fun j => J (N j) (((W j).H * (W j).H - 1) *ᵥ
        ((W j).chir *ᵥ f j))) atTop (𝓝 0)

theorem wilson_compact (l : Label) (α : Axis → ℝ) (c : Slot)
    (J : ∀ N : Side, lineSpace N →ₗ[ℂ] H) (pres : ∀ N, PreservesPairing (J N))
    (T : Submodule ℂ H) (comp : PrecompactZero l α c J) (tests : WilsonTests l α c J T) :
    ZeroCompact l α c J Tᗮ := by
  intro N growth ev ge v mem unit
  obtain ⟨u,s,mono,lim⟩ := comp N growth ev ge v mem unit
  suffices h : (u:H) ∈ Tᗮ from ⟨⟨u,h⟩,s,mono,lim⟩
  rw [Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨f,test,defect⟩ := tests N growth ev ge w hw
  let W := fun j => lineFrame (N:=N j) (angle l α) c
  let F := fun j => J (N j) ((star (W j).overlap + star (W j).overlap) *ᵥ f j)
  let R := fun j => J (N j) ((1 + star (W j).H0) *ᵥ f j)
  have compare : Tendsto (fun j => F j - R j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp defect)
    intro j
    dsimp only [F,R]
    rw [← map_sub,← Matrix.sub_mulVec]
    exact half_residual _ (pres _) _ ((magnetic_safe _ l α (ge j)).2.2 c) _
  have conv : Tendsto F atTop (𝓝 w) := by
    have q := compare.add (show Tendsto R atTop (𝓝 w) from test)
    simpa only [zero_add,sub_add_cancel] using q
  have eq := (conv.comp mono.tendsto_atTop).inner (𝕜:=ℂ) lim
  apply tendsto_nhds_unique eq
  have z : (fun j => inner ℂ (F (s j)) (J (N (s j)) (v (s j)))) = fun _ => 0 := by
    funext j
    exact tested_zero _ (pres _) (W (s j)) _ _ (mem (s j))
  rw [Function.comp_def,z]
  exact tendsto_const_nhds

theorem odd_wilson_client (l : Label) (α : Axis → ℝ)
    (J : ∀ N : Side, lineSpace N →ₗ[ℂ] H) (pres : ∀ N, PreservesPairing (J N))
    (T : Submodule ℂ H) [FiniteDimensional ℂ Tᗮ] (size : Module.finrank ℂ Tᗮ ≤ 2)
    (comp : PrecompactZero l α (0,0) J) (tests : WilsonTests l α (0,0) J T) :
    ∃ n₀ : ℕ, ∀ N : Side, n₀ ≤ N.val → ∀ n : ℕ, N.val = 2*n →
      ∀ (β : ℝ) (b : Faces N), Labelled b l → ∀ e : Order N, OddTraceLaw β l e →
        kernelDim (magnetic N l α) 0 = 2 ∧ partition β b e 0 = 0 ∧
        ((partitionPoly β b e).coeff 1).im = 0 ∧ 0 < ((partitionPoly β b e).coeff 1).re :=
  odd_smooth_client l α J (fun N => pairing_inj _ (pres N)) Tᗮ size
    (wilson_compact l α (0,0) J pres T comp tests)

#print axioms wilson_compact
#print axioms odd_wilson_client
end Actual1655.EvenFlux
