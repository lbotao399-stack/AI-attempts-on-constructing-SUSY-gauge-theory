import PairedWords.Cost

/-! Closedness of the nonnegative real ray and invariance of Gram positivity under finite reindexing. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I]

theorem real_limit {f : Filter ℕ} [f.NeBot] {x : ℕ → ℂ} {z : ℂ}
    (hx : Tendsto x f (𝓝 z))
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in f, ∃ t : ℝ, 0 ≤ t ∧ ‖x N - t‖ ≤ ε) :
    ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) := by
  let S := {u : ℂ | 0 ≤ u.re ∧ u.im = 0}
  have hc : IsClosed S := (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)
  have hm : z ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε he
    have hs := hx.eventually (Metric.ball_mem_nhds _ (half_pos he))
    obtain ⟨N,hn,t,ht,h1⟩ := (hs.and (hq _ (half_pos he))).exists
    refine ⟨(t:ℂ),⟨ht,rfl⟩,?_⟩
    apply lt_of_le_of_lt (dist_triangle z (x N) (t:ℂ))
    rw [dist_comm,dist_eq_norm,dist_eq_norm]
    rw [dist_eq_norm] at hn
    linarith
  rw [hc.closure_eq] at hm
  exact ⟨z.re,hm.1,Complex.ext rfl hm.2⟩

theorem Gram.pullback {J : Type} [Fintype J] {M : J → J → ℂ} (h : Gram M) (e : I ≃ J) :
    Gram (fun i j => M (e i) (e j)) := by
  intro c
  have eq : quadratic c (fun i j => M (e i) (e j)) = quadratic (c ∘ e.symm) M := by
    unfold quadratic
    refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
    simp
  rw [eq]
  exact h _

theorem quadratic_limit {f : Filter ℕ} {M : ℕ → I → I → ℂ} {L : I → I → ℂ}
    (h : ∀ i j, Tendsto (fun N => M N i j) f (𝓝 (L i j))) (c : I → ℂ) :
    Tendsto (fun N => quadratic c (M N)) f (𝓝 (quadratic c L)) :=
  tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (h i j).const_mul _

#print axioms PairedWords.real_limit
#print axioms PairedWords.Gram.pullback
#print axioms PairedWords.quadratic_limit

end PairedWords
end
