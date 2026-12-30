import VacuumTests.Fit

/-! Cofinal small vacuum errors from a fixed finite span force an exact representative in that span. The converse holds at every radius. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

open NativeSchwartz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

def fits (i : ι) (M : Submodule ℂ V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ v ∈ M, ‖residual C i n v‖ < ε

def sampledLabels : Prop :=
  ∀ i, ∃ M : Submodule ℂ V, FiniteDimensional ℂ M ∧ fits C i M

theorem exact_residual {i : ι} {v : V} (h : chartState C v = column Z i) (n : ℕ) :
    residual C i n v = 0 := by
  have hz : state Z (difference C i v) = 0 := by rw [difference_state,h,sub_self]
  rw [residual,zero_smear Z hz (localSample_compact _ _),LinearMap.zero_apply]

theorem fits_iff (i : ι) (M : Submodule ℂ V) [FiniteDimensional ℂ M] :
    fits C i M ↔ ∃ v ∈ M, ∀ a b, C.point v a b = (Z.fields.form i).read 0 a b := by
  constructor
  · intro h
    have hc : column Z i ∈ closure (↑(M.map (chartState C)) : Set H) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp (residual_bound C i M)
      obtain ⟨n,hn,v,hv,he⟩ := h (ε/2) (by positivity) N
      refine ⟨chartState C v,⟨v,hv,rfl⟩,?_⟩
      rw [dist_comm,dist_eq_norm]
      exact (hN n hn v hv).trans_lt (by linarith)
    rw [(M.map (chartState C)).closed_of_finiteDimensional.closure_eq] at hc
    obtain ⟨v,hv,e⟩ := hc
    exact ⟨v,hv,(label_eq C v i).mp e⟩
  rintro ⟨v,hv,h⟩ ε hε N
  exact ⟨N,le_rfl,v,hv,by rw [exact_residual C ((label_eq C v i).mpr h),norm_zero]; exact hε⟩

theorem sampled_labels_iff : sampledLabels C ↔ pointLabels C := by
  constructor
  · intro h i
    obtain ⟨M,hd,hf⟩ := h i
    letI : FiniteDimensional ℂ M := hd
    obtain ⟨v,_,hv⟩ := (fits_iff C i M).mp hf
    exact ⟨v,hv⟩
  intro h i
  obtain ⟨v,hv⟩ := h i
  exact ⟨Submodule.span ℂ {v},inferInstance,(fits_iff C i _).mpr
    ⟨v,Submodule.subset_span (Set.mem_singleton _),hv⟩⟩

theorem failed_span {i : ι} {M : Submodule ℂ V} (h : ¬fits C i M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ v ∈ M, ε ≤ ‖residual C i n v‖ := by
  unfold fits at h
  push_neg at h
  obtain ⟨ε,hε,N,he⟩ := h
  exact ⟨ε,hε,eventually_atTop.mpr ⟨N,he⟩⟩

#print axioms XuGap.VacuumTests.fits
#print axioms XuGap.VacuumTests.sampledLabels
#print axioms XuGap.VacuumTests.exact_residual
#print axioms XuGap.VacuumTests.fits_iff
#print axioms XuGap.VacuumTests.sampled_labels_iff
#print axioms XuGap.VacuumTests.failed_span

end XuGap.VacuumTests
