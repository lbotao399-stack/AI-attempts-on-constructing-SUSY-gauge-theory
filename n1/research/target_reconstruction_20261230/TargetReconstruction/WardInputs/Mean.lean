import TargetReconstruction.WardInputs.Nodes
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TargetReconstruction.VacuumSectors.FromWightman
import TargetReconstruction.VacuumSectors.Levels
import Recon.Proof.LorentzFixed

namespace TargetReconstruction.Ward
open Paper
open scoped InnerProductSpace
noncomputable section

namespace Mean

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : Space → H ≃ₗᵢ[ℂ] H)

/-- The vectors fixed by every translation form a subspace. -/
def fixed : Submodule ℂ H where
  carrier := {v | ∀ a, U a v = v}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun h k a => by rw [map_add, h a, k a]
  smul_mem' := fun c v h a => by rw [map_smul, h a]

/-- The common fixed subspace is closed. -/
theorem fixed_closed : IsClosed (fixed U : Set H) := by
  change IsClosed {v | ∀ a, U a v = v}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_eq (U a).continuous continuous_id

/-- Projection onto the fixed vectors preserves any closed invariant subspace. -/
theorem project_mem (hinv : ∀ a v, U a (U (-a) v) = v)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (stable : ∀ a v, v ∈ K → U a v ∈ K)
    {z w : H} (hz : z ∈ K) (hw : w ∈ fixed U)
    (h : ∀ v ∈ fixed U, ⟪z - w, v⟫_ℂ = 0) : w ∈ K := by
  have hp : K.starProjection w ∈ K := K.starProjection_apply_mem w
  have hf : K.starProjection w ∈ fixed U := by
    intro a
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (stable a _ hp)
    intro v hv
    have e := (U a).inner_map_map (w - K.starProjection w) (U (-a) v)
    rw [map_sub, hw a, hinv, Submodule.starProjection_inner_eq_zero _ _ (stable (-a) v hv)] at e
    exact e
  have ho := h _ ((fixed U).sub_mem hw hf)
  rw [inner_sub_left, (K.sub_starProjection_mem_orthogonal w) z hz, zero_sub, neg_eq_zero] at ho
  have he : w - K.starProjection w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left, ho, (K.sub_starProjection_mem_orthogonal w) _ hp, sub_self]
  exact (sub_eq_zero.mp he).symm ▸ hp

/-- Pairs whose translated matrix elements agree form a subspace of the Hilbert sum. -/
def equalPairs (x x' : H) : Submodule ℂ (WithLp 2 (H × H)) where
  carrier := {v | ∀ a, ⟪x, U a v.fst⟫_ℂ = ⟪x', U a v.snd⟫_ℂ}
  zero_mem' := fun a => by simp
  add_mem' := fun h k a => by
    rw [WithLp.add_fst, WithLp.add_snd, map_add, map_add, inner_add_right, inner_add_right, h a, k a]
  smul_mem' := fun c v h a => by
    rw [WithLp.smul_fst, WithLp.smul_snd, map_smul, map_smul, inner_smul_right, inner_smul_right, h a]

/-- Continuity of each matrix element makes the pair subspace closed. -/
theorem equalPairs_closed (x x' : H) : IsClosed (equalPairs U x x' : Set (WithLp 2 (H × H))) := by
  change IsClosed {v : WithLp 2 (H × H) | ∀ a, ⟪x, U a v.fst⟫_ℂ = ⟪x', U a v.snd⟫_ℂ}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_eq (by fun_prop) (by fun_prop)

end Mean

open Mean in
/-- Orthogonal projection onto fixed vectors preserves identities between translation coefficients. -/
theorem meanNode : MeanNode := by
  intro H _ _ _ U h0 hmul _
  haveI : CompleteSpace (fixed U) := (fixed_closed U).completeSpace_coe
  let P := (fixed U).starProjection
  have hp (v : H) : P v ∈ fixed U := (fixed U).starProjection_apply_mem v
  refine ⟨P, hp, fun v hv => Submodule.starProjection_eq_self_iff.mpr hv,
    (fixed U).inner_starProjection_left_eq_right, ?_⟩
  intro x y x' y' h
  let D := fun a => LinearIsometryEquiv.withLpProdCongr 2 (U a) (U a)
  have add (a b : Space) (v : H) : U a (U b v) = U (a + b) v := by rw [hmul]; rfl
  have inv (a : Space) (v : H) : U a (U (-a) v) = v := by rw [add, add_neg_cancel, h0]; rfl
  have di (a : Space) (v : WithLp 2 (H × H)) : D a (D (-a) v) = v := by
    change WithLp.toLp 2 (U a (U (-a) v.fst), U a (U (-a) v.snd)) = v
    rw [inv, inv]
    rfl
  haveI : CompleteSpace (equalPairs U x x') := (equalPairs_closed U x x').completeSpace_coe
  have stable (a) (v) (hv : v ∈ equalPairs U x x') : D a v ∈ equalPairs U x x' := by
    intro b
    change ⟪x, U b (U a v.fst)⟫_ℂ = ⟪x', U b (U a v.snd)⟫_ℂ
    rw [add, add]
    exact hv _
  have hw : WithLp.toLp 2 (P y, P y') ∈ fixed D := by
    intro a
    change WithLp.toLp 2 (U a (P y), U a (P y')) = _
    rw [hp y a, hp y' a]
  have he : WithLp.toLp 2 (P y, P y') ∈ equalPairs U x x' := by
    apply project_mem D di _ stable (z := WithLp.toLp 2 (y,y')) h hw
    intro v hv
    have hf : v.fst ∈ fixed U := fun a => congrArg WithLp.fst (hv a)
    have hs : v.snd ∈ fixed U := fun a => congrArg WithLp.snd (hv a)
    change ⟪y - P y, v.fst⟫_ℂ + ⟪y' - P y', v.snd⟫_ℂ = 0
    rw [Submodule.starProjection_inner_eq_zero _ _ hf, Submodule.starProjection_inner_eq_zero _ _ hs,
      add_zero]
  have e : ⟪x, U 0 (P y)⟫_ℂ = ⟪x', U 0 (P y')⟫_ℂ := he 0
  rw [h0] at e
  exact e

open Donor GoT LatticeGap LatticeDag.Sectors in
/-- Translation invariance implies Lorentz invariance in the original coordinates. -/
theorem invariantNode : InvariantNode := by
  intro V _ _ o T hT rT b
  obtain ⟨H, _, _, _, U, Ω, φ, W, old, rfl⟩ :
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
        (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ),
        Old o U Ω φ W ∧ T = new U Ω φ W := by
    obtain ⟨U, Ω, φ, W, h⟩ := fromWightman V o T hT rT
    exact ⟨T.H, _, _, _, U, Ω, φ, W, h⟩
  obtain ⟨d, d1, d2, d3⟩ := levels V o b
  have hF : Fields (leveled o d U Ω φ) := { old.fields with }
  have hL : LabelSpaces (leveled o d U Ω φ) := ⟨d1, d2⟩
  have hr : Relativity (leveled o d U Ω φ) := ⟨old.spectrum, old.vacuum_lor, old.covariant⟩
  have hl : Locality (leveled o d U Ω φ) :=
    ⟨fun v w e f g s => old.even v w f g s e, fun v w e e' f g s => old.odd v w f g s e e'⟩
  intro ψ hψ A
  have ht (x : E4) : U.trans x ψ = ψ := by
    have hx := hψ (toOld.symm x)
    change U.trans (toOld (toOld.symm x)) (U.lor 1 ψ) = ψ at hx
    rw [toOld.apply_symm_apply, map_one] at hx
    exact hx
  change U.trans (toOld 0) (U.lor A ψ) = ψ
  rw [map_zero, GoT.Move.trans_zero]
  exact Recon.lorentzFixed (leveled o d U Ω φ) hL ⟨d3, o.polynomial⟩ hF hl hr ψ ht A

end
end TargetReconstruction.Ward
