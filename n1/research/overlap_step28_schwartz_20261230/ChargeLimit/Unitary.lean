import ChargeLimit.EnergyNumbers

/-! Ordered data determine the cyclic representation up to the unique
unitary sending each word to the corresponding word. There is no
assertion about arbitrary larger choices of unbounded-operator domain. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Ordered
open Physical GNS GNS.Realization

structure Equivalent {T R : QuantumTheory} (V : SectorBase T) (W : SectorBase R)
    (U : T.H ≃ₗᵢ[ℂ] R.H) : Prop where
  maps : ∀ v, U (evaluation (kinBase V) v) = evaluation (kinBase W) v

variable {T R : QuantumTheory} {V : SectorBase T} {W : SectorBase R}
  {U : T.H ≃ₗᵢ[ℂ] R.H}

namespace Equivalent

lemma unique {F : T.H ≃ₗᵢ[ℂ] R.H} (h : Equivalent V W U) (g : Equivalent V W F) :
    U = F := by
  ext v
  refine (total V).induction_on v (isClosed_eq U.continuous F.continuous) ?_
  intro u
  rw [h.maps,g.maps]

lemma symm (h : Equivalent V W U) : Equivalent W V U.symm :=
  ⟨fun _ => U.symm_apply_eq.mpr (h.maps _).symm⟩

lemma word (h : Equivalent V W U) (w : Word) :
    U (vec (kinBase V) w) = vec (kinBase W) w := by
  simpa only [evaluation_ket] using h.maps (ket w)

lemma vacuum (h : Equivalent V W U) : U T.vacuum = R.vacuum := h.word []

lemma number (h : Equivalent V W U) :
    vacuumNumber (kinBase V) = vacuumNumber (kinBase W) := by
  funext w
  rw [vacuumNumber,vacuumNumber,← h.word,← h.vacuum,U.inner_map_map]

lemma poincare (h : Equivalent V W U) (a : X) (A : Spin) (v : T.H) :
    U (T.poincare a A v) = R.poincare a A (U v) := by
  refine (total V).induction_on v (isClosed_eq
    (U.continuous.comp (T.poincare a A).continuous)
    ((R.poincare a A).continuous.comp U.continuous)) ?_
  intro u
  rw [← Realization.move (kinBase V),h.maps,h.maps,Realization.move]

lemma momentum (h : Equivalent V W U) (μ : Fin 4) (v : Formal) :
    U (T.momentum μ (evaluation (kinBase V) v)) =
      R.momentum μ (evaluation (kinBase W) v) := by
  rw [momentum_eval V,h.maps,momentum_eval W]

end Equivalent

theorem unitary_iff (V : SectorBase T) (W : SectorBase R) :
    (∃! U : T.H ≃ₗᵢ[ℂ] R.H, Equivalent V W U) ↔
      vacuumNumber (kinBase V) = vacuumNumber (kinBase W) := by
  constructor
  · rintro ⟨U,h,-⟩
    exact h.number
  · intro hm
    have h : GNS.Space.Matches (entry (vacuumNumber (kinBase V)))
        (entry (vacuumNumber (kinBase W))) (LinearMap.id (R:=ℂ) (M:=Formal)) := by
      intro u v
      rw [hm]
      rfl
    let U : T.H ≃ₗᵢ[ℂ] R.H := (GNS.Realization.space V).unitary (GNS.Realization.space W) h Function.surjective_id
    have hu : Equivalent V W U :=
      ⟨fun v => (GNS.Realization.space V).unitary_embed (GNS.Realization.space W) h Function.surjective_id v⟩
    exact ⟨U,hu,fun _ g => g.unique hu⟩

theorem unitary_of_ordered (V : IsWightman T) (W : IsWightman R)
    (he : ∀ k, Agrees (sector T) (sector R) k) :
    ∃! U : T.H ≃ₗᵢ[ℂ] R.H, Equivalent (base V) (base W) U := by
  rw [unitary_iff]
  exact funext fun w => (sector_moment V w).symm.trans
    (((he w.length).moment w).trans (sector_moment W w))

end ChargeLimit.Ordered
