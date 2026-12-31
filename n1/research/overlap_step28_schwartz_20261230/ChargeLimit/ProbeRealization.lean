import ChargeLimit.ProbeExtension

/-! The dense Euclidean measurements suffice. Continuity on each
compact panel follows independently from the uniform scalar bounds
and from holomorphy. No continuity assumption on the choice of
Wick test representatives occurs in the argument. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field}
    {p : Seminorm ℂ 𝓢(Bundle k,ℂ)}

theorem realizes_of_responses {F : Functional k} (hc : L.Converges)
    (hF : Restricted F) (he : ∀ i, F (vector l i) = response L.table l i) :
    Realizes L.table l F := by
  refine ⟨hF,fun f hf => ?_⟩
  obtain ⟨n,hn⟩ := order_iff_local.mp hf
  have ht : ContinuousOn (fun x => factor l * continuation F (euclidean x)) (panel k n) :=
    continuousOn_const.mul (hF.holomorphic.continuousOn.comp euclidean_cont.continuousOn
      (fun x hx => (chamber_iff x).mp (panel_inside k n hx)))
  obtain ⟨A,hA⟩ := local_form _ ht
  obtain ⟨B,hB⟩ := hc.localLinear l n
  have hp (u : localTests k n) : project l (continuation F) u.val = A u := by
    rw [← hA]
    simp only [project,mul_assoc]
  have hh : A = B := by
    ext1 u
    refine (sample_dense k n).induction_on u (isClosed_eq A.continuous B.continuous) ?_
    intro i
    rw [← hB,← hp,(wick_test l (local_order (sampleAt k n i))).choose_spec F hF]
    exact he (n,i)
  exact (hB ⟨f,hn⟩).trans ((congrFun (congrArg DFunLike.coe hh.symm) _).trans (hp ⟨f,hn⟩).symm)

theorem Checks.realizes (h : Checks L l p) (hc : L.Converges) (hp : Continuous p) :
    Realizes L.table l (L.table.momentum l) ∧ ∀ φ, ‖L.table.momentum l φ‖ ≤ p φ := by
  obtain ⟨F,hb,hF,he⟩ := h.extension hc hp
  have hr := realizes_of_responses hc hF he
  rw [hr.momentum]
  exact ⟨hr,hb⟩

theorem CountedBounds.envelope (h : CountedBounds L) (hc : L.Converges) :
    Envelope L.table := by
  apply envelope_iff.mpr
  intro k l
  obtain ⟨J,M,hM⟩ := h.2 l
  exact (Checks.realizes hM hc (control_continuous _ _ _)).1

lemma column_along {z : 𝓢(Bundle k,ℂ) × (ℕ → ℂ)} (hz : z ∈ columns L l) (σ : ℕ → ℕ) :
    (z.1,z.2 ∘ σ) ∈ columns (L.along σ) l := by
  induction hz using Submodule.span_induction with
  | mem v hv =>
    change Column _ _ v at hv
    cases hv with
    | ordered f hf => exact Submodule.subset_span (Column.ordered f hf)
    | outside n g hg φ => exact Submodule.subset_span (Column.outside n g hg φ)
  | zero => exact (columns (L.along σ) l).zero_mem
  | add _ _ _ _ hu hv => exact (columns (L.along σ) l).add_mem hu hv
  | smul z _ _ hu => exact (columns (L.along σ) l).smul_mem z hu

end ChargeLimit.Reconstruction
