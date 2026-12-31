import ChargeLimit.RegulatorEnvelope
import ChargeLimit.ChamberData

/-! Every continuous control can be enlarged to a natural multiple
of finitely many Schwartz seminorms. The cost of a linear combination
is calculated modulo the cut relations, independently of the action,
renormalizations and all observed correlations. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology NNReal
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field}

def control (k : ℕ) (J : Jets) (M : ℕ) : Seminorm ℂ 𝓢(Bundle k,ℂ) :=
  (M : ℝ≥0) • J.sup (schwartzSeminormFamily ℂ (Bundle k) ℂ)

lemma control_continuous (k : ℕ) (J : Jets) (M : ℕ) : Continuous (control k J M) :=
  (Seminorm.continuous_finsetSup
    (s:=J) fun i _ => (schwartz_withSeminorms ℂ (Bundle k) ℂ).continuous_seminorm i).const_smul
      (M : ℝ≥0)

lemma control_cofinal (p : Seminorm ℂ 𝓢(Bundle k,ℂ)) (hp : Continuous p) :
    ∃ (J : Jets) (M : ℕ), p ≤ control k J M := by
  obtain ⟨J,C,_,hc⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Bundle k) ℂ) p hp
  obtain ⟨M,hM⟩ := exists_nat_ge (C:ℝ)
  refine ⟨J,M,fun f => (hc f).trans ?_⟩
  change (C:ℝ) * _ ≤ ((M:ℝ≥0):ℝ) * _
  rw [NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_right hM (apply_nonneg _ f)

def offsets (k : ℕ) : Submodule ℂ 𝓢(Bundle k,ℂ) :=
  Submodule.span ℂ {φ | ∃ (n : ℕ) (g : Test), (∀ x ∈ allowed n, g x = 0) ∧
    ∃ ψ, φ = multiplier (tailSum k n) g ψ}

lemma offset_column {φ : 𝓢(Bundle k,ℂ)} (h : φ ∈ offsets k) : (φ,0) ∈ columns L l := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n,g,hg,ψ,rfl⟩ := hu
    exact Submodule.subset_span (Column.outside n g hg ψ)
  | zero => exact (columns L l).zero_mem
  | add u v _ _ hu hv =>
    simpa using (columns L l).add_mem hu hv
  | smul z u _ hu =>
    simpa using (columns L l).smul_mem z hu

def cost (p : Seminorm ℂ 𝓢(Bundle k,ℂ)) (φ : 𝓢(Bundle k,ℂ)) : ℝ :=
  sInf (Set.range fun b : offsets k => p (φ + b.val))

lemma le_cost {p : Seminorm ℂ 𝓢(Bundle k,ℂ)} {φ : 𝓢(Bundle k,ℂ)} {t : ℝ} :
    t ≤ cost p φ ↔ ∀ b : offsets k, t ≤ p (φ + b.val) := by
  have hb : BddBelow (Set.range fun b : offsets k => p (φ + b.val)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨b,rfl⟩
    exact apply_nonneg _ _
  exact (le_csInf_iff hb (Set.range_nonempty _)).trans Set.forall_mem_range

lemma Estimate.cost_bound {p : Seminorm ℂ 𝓢(Bundle k,ℂ)}
    (h : Estimate L l p) {φ : 𝓢(Bundle k,ℂ)} {r : ℕ → ℂ}
    (hr : (φ,r) ∈ columns L l) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ‖r m‖ ≤ cost p φ + ε := by
  have ha : ¬ cost p φ + ε/2 ≤ cost p φ :=
    not_le.mpr (lt_add_of_pos_right _ (half_pos hε))
  rw [le_cost,not_forall] at ha
  obtain ⟨b,hb⟩ := ha
  have ht := h _ ((columns L l).add_mem hr (offset_column b.property)) _ (half_pos hε)
  filter_upwards [ht] with m hm
  simp only [Prod.fst_add,Prod.snd_add,add_zero] at hm
  linarith

end ChargeLimit.Reconstruction
