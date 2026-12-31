import ChargeLimit.ListsLimits

/-! An exact finite-list criterion for a bounded interacting charged
law satisfying the given short-distance comparisons. Existence of
solutions of the simultaneous finite problems remains an input. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Feasibility
open Physical Ordered Reflection Reconstruction Coordinates
variable {B : TestFamily} {C : Choice} {u : ℕ → Box}

lemma readings {k : ℕ} (l : Fin k → Paper.Field) (u : ℕ → Box) (C : Choice) (n : ℕ) :
    response ((u n).table C.c) l = measured (system C u) l n := rfl

lemma frequency_iff {k : ℕ} (l : Fin k → Paper.Field) (J : Jets) (M : ℕ) :
    (∀ s a r, Demand.frequency l J M s a r ∈ achieved B C u) ↔
      Checks (system C u) l (control k J M) := by
  simp only [achieved,Set.mem_setOf_eq,holds,readings,Checks]

lemma panel_iff :
    (∀ {k} (l : Fin k → Paper.Field) n, ∃ J M, Demand.distribution l n J M ∈ achieved B C u) ↔
      (system C u).SampleBounds := by
  rw [← Ordered.Panel.finite_bounds_iff]
  simp only [Ordered.Panel.FiniteBounds,achieved,Set.mem_setOf_eq,holds]
  rfl

theorem complete_iff : Complete (achieved B C u) ↔
    RawTests B C.P (system C u) C.z C.y C.w ∧ Compares C (system C u) := by
  constructor
  · intro h
    refine ⟨⟨scale_iff.mp h.scaling,⟨(panel_iff (B:=B) (C:=C) (u:=u)).mp h.panels,?_⟩,
      reflection_iff.mp h.reflection,fun k =>
        (h.charts k).imp fun _ h' p hp => h' ⟨p,hp⟩,h.projection,
      ⟨C.nonzero,h.vacuum,h.equations⟩⟩,compares_iff.mp ⟨h.pair,h.double⟩⟩
    intro k l
    obtain ⟨J,M,hM⟩ := h.envelope l
    exact ⟨J,M,(frequency_iff l J M).mp hM⟩
  rintro ⟨h,hs⟩
  have hc := (compares_iff (B:=B)).mpr hs
  refine ⟨scale_iff.mpr h.scaling,(panel_iff (B:=B) (C:=C) (u:=u)).mpr h.bounds.1,
    ?_,reflection_iff.mpr h.reflected,?_,h.rows,h.ward.vacuum,h.ward.equations,
    hc.1,hc.2⟩
  · intro k l
    obtain ⟨J,M,hM⟩ := h.bounds.2 l
    exact ⟨J,M,(frequency_iff l J M).mpr hM⟩
  intro k
  obtain ⟨n,hn⟩ := h.charts k
  exact ⟨n,fun p => hn p.val p.property⟩

theorem feasible_iff : Feasible B C ↔ ∃ u : ℕ → Box,
    RawTests B C.P (system C u) C.z C.y C.w ∧ Compares C (system C u) :=
  lists_iff.trans (exists_congr fun _ => complete_iff)

def Realized (C : Choice) : Prop :=
  ∃ u : ℕ → Box, Compares C (system C u) ∧
    ChargedLaw (system C u) C.z C.y C.w Interacting

theorem criterion (B : TestFamily) (C : Choice) : Feasible B C ↔ Realized C := by
  constructor
  · intro hf
    obtain ⟨u,h,hs⟩ := feasible_iff.mp hf
    have ht : Free.LatticeShort (system C u) := ⟨C.g,C.r,C.d,C.probe,C.matched,hs⟩
    obtain ⟨σ,hσ,he⟩ := h.extract (sequence C.c u).canonical ht
    exact ⟨u ∘ σ,Free.LatticeComparison.along hs hσ.tendsto_atTop,he⟩
  rintro ⟨u,hs,h⟩
  have ht : ChargedLaw (system C u) C.z C.y C.w (fun _ => True) := by
    obtain ⟨S,ms,P,R,hu,hb,hw⟩ := h
    exact ⟨S,ms,P,R,hu,hb,fun s => ⟨(hw s).1,trivial⟩⟩
  exact feasible_iff.mpr ⟨u,((raw_iff B C.P (sequence C.c u).canonical).mpr ht).1,hs⟩

theorem Feasible.construct (h : Feasible B C) : Paper.SuperYangMills := by
  obtain ⟨_,_,hc⟩ := (criterion B C).mp h
  exact hc.construct

end ChargeLimit.Feasibility
