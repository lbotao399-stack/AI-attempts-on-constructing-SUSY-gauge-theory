import CartanNullity
import CartanPhase

/-! Passing an upper multiplicity bound through compactness. The charged
smooth limit and continuum dimension bound are explicit external inputs. -/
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

abbrev lineSpace (N : Side) := LineSite N → ℂ

def lineZero (l : Label) (α : Axis → ℝ) (c : Slot) (N : Side) :
    Submodule ℂ (lineSpace N) :=
  LinearMap.ker (Matrix.mulVecLin (lineFrame (N:=N) (angle l α) c).overlap)

/-- One normalized lattice zero sequence at a time, along even sides.
The limiting space is supplied independently of the sequence. -/
def ZeroCompact (l : Label) (α : Axis → ℝ) (c : Slot)
    (J : ∀ N : Side, lineSpace N →ₗ[ℂ] H) (K : Submodule ℂ H) : Prop :=
  ∀ (N : ℕ → Side), Tendsto (fun j => (N j).val) atTop atTop →
    (∀ j, Even (N j).val) → (∀ j, 20 ≤ (N j).val) →
    ∀ (v : ∀ j, lineSpace (N j)), (∀ j, v j ∈ lineZero l α c (N j)) →
      (∀ j, ‖J (N j) (v j)‖ = 1) →
      ∃ (u : K) (s : ℕ → ℕ), StrictMono s ∧
        Tendsto (fun j => J (N (s j)) (v (s j))) atTop (𝓝 (u : H))

theorem avoid_target {E : Type} [AddCommGroup E] [Module ℂ E] (P : Submodule ℂ E)
    (J : E →ₗ[ℂ] H) (inj : Function.Injective J)
    (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    (big : Module.finrank ℂ K < Module.finrank ℂ P) :
    ∃ v : E, v ∈ P ∧ ‖J v‖ = 1 ∧ K.orthogonalProjectionOnto (J v) = 0 := by
  let A : P →ₗ[ℂ] K := K.orthogonalProjectionOnto.toLinearMap.comp (J.comp P.subtype)
  have ne : A.ker ≠ ⊥ := by
    intro h
    exact big.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h))
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have kn : K.orthogonalProjectionOnto (J v) = 0 := hv
  have n : J v ≠ 0 := fun e => nv (Subtype.ext (inj (e.trans (map_zero J).symm)))
  have p : 0 < ‖J v‖ := norm_pos_iff.mpr n
  refine ⟨((‖J v‖ : ℝ) : ℂ)⁻¹ • (v:E), P.smul_mem _ v.property, ?_, ?_⟩
  · rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
      inv_mul_cancel₀ p.ne']
  rw [map_smul,map_smul,kn,smul_zero]

theorem charged_upper (l : Label) (α : Axis → ℝ) (c : Slot)
    (J : ∀ N : Side, lineSpace N →ₗ[ℂ] H) (inj : ∀ N, Function.Injective (J N))
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] (comp : ZeroCompact l α c J K) :
    ∃ n₀ : ℕ, ∀ N : Side, n₀ ≤ N.val → Even N.val →
      lineDim (N:=N) (angle l α) c ≤ Module.finrank ℂ K := by
  classical
  by_contra! bad
  choose N ge ev lt using fun j : ℕ => bad (max 20 j)
  have ge20 (j : ℕ) : 20 ≤ (N j).val := (le_max_left _ _).trans (ge j)
  have growth : Tendsto (fun j => (N j).val) atTop atTop :=
    tendsto_atTop_mono (fun j => (le_max_right _ _).trans (ge j)) tendsto_id
  choose v mem unit zero using fun j =>
    avoid_target (lineZero l α c (N j)) (J (N j)) (inj _) K (lt j)
  obtain ⟨u,s,_,lim⟩ := comp N growth ev ge20 v mem unit
  have n : ‖(u:H)‖ = 1 := by
    apply tendsto_nhds_unique lim.norm
    simp only [unit]
    exact tendsto_const_nhds
  have h := (K.orthogonalProjectionOnto.continuous.tendsto _).comp lim
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h
  have e : u = 0 := by
    apply tendsto_nhds_unique h
    simp only [Function.comp_def,zero]
    exact tendsto_const_nhds
  simp [e] at n

#print axioms avoid_target
#print axioms charged_upper
end Actual1655.EvenFlux
