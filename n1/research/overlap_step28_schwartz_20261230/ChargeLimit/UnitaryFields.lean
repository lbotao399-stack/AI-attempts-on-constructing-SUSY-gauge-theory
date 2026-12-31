import ChargeLimit.Unitary

/-! The unitary respects all unbounded products on the two
algebraic word domains. -/
noncomputable section
open Paper
namespace ChargeLimit.Ordered.Equivalent
open Physical GNS GNS.Realization
variable {T R : QuantumTheory} {V : SectorBase T} {W : SectorBase R}
  {U : T.H ≃ₗᵢ[ℂ] R.H}

lemma domain (h : Equivalent V W U) (v : Formal) :
    U (domainEval (kinBase V) v) = domainEval (kinBase W) v := by
  rw [domainEval_val,domainEval_val,h.maps]

lemma represented (V : SectorBase T) {u : T.domain} (hu : u ∈ polynomials (kinBase V)) :
    ∃ v, domainEval (kinBase V) v = u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact ⟨ket w,domainEval_ket _ _⟩
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  | smul z y _ hy =>
    obtain ⟨v,rfl⟩ := hy
    exact ⟨z • v,map_smul _ _ _⟩

lemma represents (V : SectorBase T) (v : Formal) :
    domainEval (kinBase V) v ∈ polynomials (kinBase V) := by
  induction v using atom_induction with
  | hz => rw [map_zero]; exact Submodule.zero_mem _
  | ha u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | hs z w =>
    rw [map_smul,domainEval_ket]
    exact Submodule.smul_mem _ _ (word_mem _ w)

lemma maps_core (h : Equivalent V W U) (u : T.domain) (hu : u ∈ polynomials (kinBase V)) :
    ∃ v : R.domain, v ∈ polynomials (kinBase W) ∧ U u = v := by
  obtain ⟨v,rfl⟩ := represented V hu
  exact ⟨_,represents W v,h.domain v⟩

lemma field (h : Equivalent V W U) (l : Paper.Field) (f : Test)
    (u : T.domain) (v : R.domain) (hu : u ∈ polynomials (kinBase V)) (he : U u = v) :
    U (T.field l f u) = R.field l f v := by
  obtain ⟨w,rfl⟩ := represented V hu
  have hw : v = domainEval (kinBase W) w := Subtype.ext (he.symm.trans (h.domain w))
  rw [hw,← prepend_eval,← prepend_eval,h.domain]

lemma current (h : Equivalent V W U) (z y : ℂ) (μ α : Fin 4) (f : Test)
    (u : T.domain) (v : R.domain) (hu : u ∈ polynomials (kinBase V)) (he : U u = v) :
    U (T.supercurrent z y μ α f u) = R.supercurrent z y μ α f v := by
  simp only [QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul,map_sum,map_smul,fun l => h.field l f u v hu he]

end ChargeLimit.Ordered.Equivalent
