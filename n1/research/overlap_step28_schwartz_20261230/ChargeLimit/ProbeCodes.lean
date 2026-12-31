import ChargeLimit.ProbeCost

/-! Countable numerical tests with constants chosen before measuring
the signed data. Each left side is one finite linear combination
at one regulator. Only the upper limit enters the test. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field}

abbrev Index := ℕ × ℕ
abbrev Codes := Finset Index

def coefficients (s : Codes) : ℕ → (↥s → ℂ) :=
  (TopologicalSpace.exists_dense_seq (↥s → ℂ)).choose

lemma coefficients_dense (s : Codes) : DenseRange (coefficients s) :=
  (TopologicalSpace.exists_dense_seq (↥s → ℂ)).choose_spec

def mix {E : Type} [AddCommMonoid E] [SMul ℂ E]
    (s : Codes) (a : ↥s → ℂ) (v : Index → E) := ∑ i : ↥s, a i • v i.val

lemma mix_continuous {E : Type} [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℂ E] (s : Codes) (v : Index → E) :
    Continuous (fun a => mix s a v) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

def vector (l : Fin k → Paper.Field) (i : Index) : 𝓢(Bundle k,ℂ) :=
  (wick_test l (local_order (sampleAt k i.1 i.2))).choose

def measured (L : Regulators) (l : Fin k → Paper.Field) (m : ℕ) (i : Index) : ℂ :=
  L.correlation l (sampleAt k i.1 i.2).val m

def response (D : Data) (l : Fin k → Paper.Field) (i : Index) : ℂ :=
  D.get l (sampleAt k i.1 i.2).val

def Checks (L : Regulators) (l : Fin k → Paper.Field) (p : Seminorm ℂ 𝓢(Bundle k,ℂ)) : Prop :=
  ∀ (s : Codes) (n r : ℕ), ∀ᶠ m in atTop,
    ‖mix s (coefficients s n) (measured L l m)‖ ≤
      cost p (mix s (coefficients s n) (vector l)) + node r

def CountedBounds (L : Regulators) : Prop :=
  L.SampleBounds ∧ ∀ {k} (l : Fin k → Paper.Field), ∃ (J : Jets) (M : ℕ),
    Checks L l (control k J M)

lemma mix_column (L : Regulators) (l : Fin k → Paper.Field) (s : Codes) (a : ↥s → ℂ) :
    (mix s a (vector l),fun m => mix s a (measured L l m)) ∈ columns L l := by
  let v := fun i : ↥s => (vector l i.val,fun m => measured L l m i.val)
  have he : (mix s a (vector l),fun m => mix s a (measured L l m)) = ∑ i, a i • v i := by
    apply Prod.ext
    · simp [v,mix,Prod.fst_sum]
    · funext m
      simp [v,mix,Prod.snd_sum,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Column.ordered _ (local_order (sampleAt k i.val.1 i.val.2))))

theorem Asymptotic.counted (h : Asymptotic L) : CountedBounds L := by
  refine ⟨L.bounds_iff.mp h.bounded,fun {k} l => ?_⟩
  obtain ⟨p,hp,he⟩ := h l
  obtain ⟨J,M,hj⟩ := control_cofinal p hp
  have hm : Estimate L l (control k J M) := fun z hz ε hε =>
    (he _ hz ε hε).mono fun _ ha => ha.trans (add_le_add_left (hj _) _)
  exact ⟨J,M,fun s n r => hm.cost_bound (mix_column L l s (coefficients s n)) _ (node_pos r)⟩

lemma Checks.along {p : Seminorm ℂ 𝓢(Bundle k,ℂ)} (h : Checks L l p)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : Checks (L.along σ) l p :=
  fun s n r => hσ.eventually (h s n r)

lemma CountedBounds.along (h : CountedBounds L) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    CountedBounds (L.along σ) := by
  refine ⟨Regulators.SampleBounds.along h.1 σ,fun {_} l => ?_⟩
  obtain ⟨J,M,hj⟩ := h.2 l
  exact ⟨J,M,Checks.along hj hσ⟩

end ChargeLimit.Reconstruction
