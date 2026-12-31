import PatchGap.Strict
import HeldChart.Logarithm

/-! Compactness on a fixed physical patch brings every rooted minimizer into the unique local inverse neighborhood. No quantitative estimate is assumed on the minimizing frame. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

theorem continuous_energy : Continuous (fun p : Pairs S × (S → SU2) => energy p.1 p.2) := by
  have h (x : S) : Continuous (fun p : Pairs S × (S → SU2) => fundamental (p.2 x)) :=
    HeldChart.continuous_input.comp ((continuous_apply x).comp continuous_snd)
  have d (x y : S) : Continuous (fun p : Pairs S × (S → SU2) => p.1 x y) :=
    (continuous_apply y).comp ((continuous_apply x).comp continuous_fst)
  unfold energy
  apply Continuous.div_const
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  exact continuous_const.sub (scalar.continuous.comp
    (((h x).mul (continuous_const.add (d x y))).mul (adj.continuous.comp (h y))))

theorem rooted_min (r : S) (M : Pairs S) : ∃ h, h r = 1 ∧ minimal M h := by
  have a : Continuous (energy M) := by
    have a : Continuous (fun h : S → SU2 => (M,h)) := continuous_const.prodMk continuous_id
    have b := (continuous_energy (S := S)).comp a
    simp only [Function.comp_def] at b
    exact b
  obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty a.continuousOn
  refine ⟨fun x => (k r)⁻¹*k x,inv_mul_cancel _,fun j => ?_⟩
  rw [energy_left]
  exact hk (Set.mem_univ j)

theorem closed_min (r : S) :
    IsClosed {p : Pairs S × (S → SU2) | p.2 r = 1 ∧ minimal p.1 p.2} := by
  have h : IsClosed {p : Pairs S × (S → SU2) | p.2 r = 1} :=
    isClosed_eq ((continuous_apply r).comp continuous_snd) continuous_const
  have k (j : S → SU2) :
      IsClosed {p : Pairs S × (S → SU2) | energy p.1 p.2 ≤ energy p.1 j} :=
    by
      have a : Continuous (fun p : Pairs S × (S → SU2) => (p.1,j)) :=
        continuous_fst.prodMk continuous_const
      have b := (continuous_energy (S := S)).comp a
      simp only [Function.comp_def] at b
      exact isClosed_le (continuous_energy (S := S)) b
  simpa only [← Set.setOf_forall,minimal,Set.setOf_and] using h.inter (isClosed_iInter k)

theorem cluster (r : S) {p : Pairs S × (S → SU2) → Prop}
    (a : ∀ᶠ x in 𝓝 ((0,1) : Pairs S × (S → SU2)), p x) :
    ∀ᶠ M in 𝓝 (0 : Pairs S), ∀ h, h r = 1 → minimal M h → p (M,h) := by
  let T := {x : Pairs S × (S → SU2) | x.2 r = 1 ∧ minimal x.1 x.2}
  have inside : ({0} : Set (Pairs S)) ×ˢ (Set.univ : Set (S → SU2)) ⊆
      Tᶜ ∪ interior {x | p x} := by
    rintro ⟨M,h⟩ ⟨(rfl : M = 0),_⟩
    by_cases b : (0,h) ∈ T
    · rw [show h = 1 from flat_minimal b.1 b.2]
      exact Or.inr (mem_interior_iff_mem_nhds.mpr a)
    exact Or.inl b
  obtain ⟨u,v,hu,_,su,sv,w⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    ((closed_min r).isOpen_compl.union isOpen_interior) inside
  filter_upwards [hu.mem_nhds (su (Set.mem_singleton 0))] with M hM h e m
  exact interior_subset ((w (show (M,h) ∈ u ×ˢ v from ⟨hM,sv (Set.mem_univ _)⟩)).resolve_left
    (fun b => b ⟨e,m⟩))

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.continuous_energy
#print axioms XuGap.PatchGap.rooted_min
#print axioms XuGap.PatchGap.closed_min
#print axioms XuGap.PatchGap.cluster
