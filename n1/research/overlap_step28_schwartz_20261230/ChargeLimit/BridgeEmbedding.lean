import ChargeLimit.BridgeReadings
import ChargeLimit.FormAlgebra
import ChargeLimit.CoreVacuum

/-! The cyclic realization of the real word moments
embeds isometrically in the Euclidean Gram completion.
It need not exhaust the latter. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
variable {C : Carrier G} {V : Evolution C S} {A : Rows V.flow} {Ω : UnitEnd V.flow}

structure Placement (W : SectorBase T) (V : Evolution C S) (A : Rows V.flow)
    (Ω : UnitEnd V.flow) where
  map : T.H →ₗᵢ[ℂ] C.H
  realize : ∀ x, map (evaluation (kinBase W) x) = A.prepare Ω x

theorem place (ha : Reflected A) (W : SectorBase T)
    (h : vacuumNumber (kinBase W) = (A.data Ω.ends).moment) :
    Nonempty (Placement W V A Ω) := by
  let F : Heat.Words Formal T.H := ⟨evaluation (kinBase W),total W⟩
  have he (x : Formal) : ‖A.prepare Ω x‖ = ‖F.eval x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hg := pairing (kinBase W) x x
    rw [h,← ha.gram_pair Ω,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hg
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow]
    exact hg.symm
  obtain ⟨L,hL⟩ := F.extend (A.prepare Ω) (C := 1) (fun x => by rw [he,one_mul])
  have hn (v : T.H) : ‖L v‖ = ‖v‖ := by
    refine F.total.induction_on v (isClosed_eq L.continuous.norm continuous_norm) ?_
    intro x
    rw [hL,he]
  exact ⟨⟨⟨L.toLinearMap,hn⟩,hL⟩⟩

namespace Placement
variable (e : Placement W V A Ω)

lemma word (l : Word) : e.map (vec (kinBase W) l) = A.vector Ω l := by
  rw [← evaluation_ket,e.realize,Rows.prepare_ket]

theorem empty (ha : Reflected A) : e.map T.vacuum = Ω.vec :=
  (e.word []).trans (ha.empty Ω)

theorem shifts (ha : Reflected A) (x : X) (l : Word) :
    e.map (T.poincare x 1 (vec (kinBase W) l)) = V.full.edge x (e.map (vec (kinBase W) l)) := by
  rw [← evaluation_ket,← Realization.move,motion_shift,e.realize,e.realize,
    Rows.prepare_ket,Rows.prepare_ket]
  apply tendsto_nhds_unique_of_eventuallyEq (V.full.tick _) (V.full.limit x _)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (ha.translation Ω l ht x).symm

theorem translates (ha : Reflected A) (x : X) (v : T.H) :
    e.map (T.poincare x 1 v) = V.full.edge x (e.map v) := by
  apply (total W).induction_on (p := fun z =>
    e.map (T.poincare x 1 z) = V.full.edge x (e.map z)) v
    (isClosed_eq (e.map.continuous.comp (T.poincare x 1).continuous)
      ((V.full.unitary x).continuous.comp e.map.continuous))
  intro P
  induction P using atom_induction with
  | hz => simp [show V.full.edge x 0 = 0 from map_zero (V.full.unitary x)]
  | ha _ _ hu hv => simp only [map_add,V.full.plus,hu,hv]
  | hs z l => simp only [map_smul,V.full.scale,evaluation_ket,e.shifts ha]

end Placement
end ChargeLimit.Heat.Bridge
