import ChargeLimit.ProbeCodes

/-! The countable tests determine a Hahn-Banach extension on every
convergent subsequence. Its bound does not depend on the subsequence.
Density is needed only in finite-dimensional coefficient spaces. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field}
    {p : Seminorm ℂ 𝓢(Bundle k,ℂ)}

lemma mix_limit (hc : L.Converges) (l : Fin k → Paper.Field) (s : Codes) (a : ↥s → ℂ) :
    Tendsto (fun m => mix s a (measured L l m)) atTop (𝓝 (mix s a (response L.table l))) :=
  tendsto_finsetSum _ fun i _ =>
    (hc.limit l _ (local_order (sampleAt k i.val.1 i.val.2))).const_smul (a i)

lemma Checks.bound (h : Checks L l p) (hc : L.Converges) (hp : Continuous p)
    (s : Codes) (a : ↥s → ℂ) (b : offsets k) :
    ‖mix s a (response L.table l)‖ ≤ p (mix s a (vector l) + b.val) := by
  refine (coefficients_dense s).induction_on a (isClosed_le
    (mix_continuous _ _).norm (hp.comp ((mix_continuous _ _).add continuous_const))) ?_
  intro n
  apply le_cost.mp (show ‖mix s (coefficients s n) (response L.table l)‖ ≤
      cost p (mix s (coefficients s n) (vector l)) from ?_) b
  have ht : Tendsto node atTop (𝓝 0) := node_tendsto.mono_right nhdsWithin_le_nhds
  have he := ht.const_add (cost p (mix s (coefficients s n) (vector l)))
  rw [add_zero] at he
  exact ge_of_tendsto he (Eventually.of_forall fun r =>
    le_of_tendsto (mix_limit hc _ s _).norm (h s n r))

lemma mix_linear {E : Type} [AddCommMonoid E] [Module ℂ E] (v : Index → E) (a : Index →₀ ℂ) :
    Finsupp.linearCombination ℂ v a = mix a.support (fun i => a i.val) v := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,mix,Finset.univ_eq_attach]
  exact (Finset.sum_attach _ (fun i => a i • v i)).symm

def readings (D : Data) (l : Fin k → Paper.Field) : Set (𝓢(Bundle k,ℂ) × ℂ) :=
  Set.range (fun i => (vector l i,response D l i)) ∪
  Set.range (fun b : offsets k => (b.val,0))

lemma readings_decompose {D : Data} {u : 𝓢(Bundle k,ℂ) × ℂ}
    (h : u ∈ Submodule.span ℂ (readings D l)) :
    ∃ (a : Index →₀ ℂ) (b : offsets k),
      u.1 = Finsupp.linearCombination ℂ (vector l) a + b.val ∧
      u.2 = Finsupp.linearCombination ℂ (response D l) a := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨i,rfl⟩|⟨b,rfl⟩
    · exact ⟨Finsupp.single i 1,0,by simp,by simp⟩
    · exact ⟨0,b,by simp,by simp⟩
  | zero => exact ⟨0,0,by simp,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,b,ha,hb⟩ := hu
    obtain ⟨c,d,hc,hd⟩ := hv
    exact ⟨a+c,b+d,by simp [ha,hc,add_add_add_comm],by simp [hb,hd]⟩
  | smul z u _ hu =>
    obtain ⟨a,b,ha,hb⟩ := hu
    exact ⟨z • a,z • b,by simp [ha,smul_add],by simp [hb]⟩

theorem Checks.extension (h : Checks L l p) (hc : L.Converges) (hp : Continuous p) :
    ∃ F : Functional k, (∀ φ, ‖F φ‖ ≤ p φ) ∧ Restricted F ∧
      ∀ i, F (vector l i) = response L.table l i := by
  letI := (schwartz_withSeminorms ℂ (Bundle k) ℂ).toPolynormableSpace
  have hb : ∀ z ∈ Submodule.span ℂ (readings L.table l), ‖z.2‖ ≤ p z.1 := by
    intro z hz
    obtain ⟨a,b,ha,hb⟩ := readings_decompose hz
    rw [ha,hb,mix_linear,mix_linear]
    exact h.bound hc hp _ _ b
  obtain ⟨F,hb,hF⟩ := extend_bound hp hb
  refine ⟨F,hb,?_,fun i => hF _ (Or.inl (Set.mem_range_self i))⟩
  intro n g hg φ
  let b : offsets k := ⟨_,Submodule.subset_span ⟨n,g,hg,φ,rfl⟩⟩
  exact hF _ (Or.inr (Set.mem_range_self b))

end ChargeLimit.Reconstruction
