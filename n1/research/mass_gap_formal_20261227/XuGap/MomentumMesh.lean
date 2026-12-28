import XuGap.ContinuumSector
import XuGap.RestSpace

/-!
# Measurable finite approximations to the joint spectrum

The partition is taken on a compact set in the continuous spectrum.
An atom on the boundary is assigned to one cell. All cell tags lie
in the compact set and the translation is approximated uniformly
on the band at each fixed displacement.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap

theorem finite_mesh {K : Set FourMomentum} (hc : IsCompact K) (ho : 0 ∈ K)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ g : SimpleFunc FourMomentum FourMomentum,
      (∀ p, g p ∈ K) ∧ ∀ p ∈ K, dist p (g p) < δ := by
  classical
  have h : ∃ (g : SimpleFunc FourMomentum FourMomentum) (V : Set FourMomentum),
      (∀ p, g p ∈ K) ∧ MeasurableSet V ∧ K ⊆ V ∧ ∀ p ∈ V, dist p (g p) < δ := by
    apply hc.induction_on (p := fun U =>
      ∃ (g : SimpleFunc FourMomentum FourMomentum) (V : Set FourMomentum),
        (∀ p, g p ∈ K) ∧ MeasurableSet V ∧ U ⊆ V ∧ ∀ p ∈ V, dist p (g p) < δ)
    · exact ⟨SimpleFunc.const _ 0,∅,fun _ => ho,MeasurableSet.empty,Subset.refl _,
        fun _ h => False.elim h⟩
    · rintro A B hab ⟨g,V,hg,hv,hs,h⟩
      exact ⟨g,V,hg,hv,hab.trans hs,h⟩
    · rintro _ _ ⟨g,V,hg,hv,hs,h⟩ ⟨g',V',hg',hv',hs',h'⟩
      refine ⟨g.piecewise V hv g',V ∪ V',?_,hv.union hv',union_subset_union hs hs',?_⟩
      · intro p
        rw [SimpleFunc.piecewise_apply]
        split <;> first | exact hg _ | exact hg' _
      · intro p hp
        rw [SimpleFunc.piecewise_apply]
        split
        · exact h _ ‹_›
        · exact h' _ (hp.resolve_left ‹_›)
    · intro x hx
      exact ⟨ball x δ,nhdsWithin_le_nhds (ball_mem_nhds x hd),SimpleFunc.const _ x,
        ball x δ,fun _ => hx,measurableSet_ball,Subset.refl _,fun _ h => h⟩
  obtain ⟨g,V,hg,_,hs,h⟩ := h
  exact ⟨g,hg,fun p hp => h _ (hs hp)⟩

def jointVector : FourMomentum →L[ℝ] Momentum :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p =>
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cases p.1 (fun i => p.2 i))
      map_add' := by intro x y; ext i; cases i using Fin.cases <;> rfl
      map_smul' := by intro c x; ext i; cases i using Fin.cases <;> rfl }

theorem jointVector_pair (p : FourMomentum) (x : Momentum) :
    ⟪x,jointVector p⟫_ℝ = (splitPosition x).1 * p.1 + ⟪(splitPosition x).2,p.2⟫_ℝ := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  rw [mul_comm]
  rfl

theorem jointVector_norm (p : FourMomentum) : ‖jointVector p‖ ≤ 2 * ‖p‖ := by
  have h : ‖jointVector p‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  have a := pow_le_pow_left₀ (norm_nonneg p.1) (norm_fst_le p) 2
  have b := pow_le_pow_left₀ (norm_nonneg p.2) (norm_snd_le p) 2
  nlinarith [norm_nonneg (jointVector p),norm_nonneg p]

theorem scaled_phase (r : ℝ) (p : FourMomentum) (x : Momentum) :
    offsetPhase (r • jointVector p) x = translationWave (splitPosition (r • x)) p := by
  rw [offsetPhase,real_inner_smul_right,← real_inner_smul_left,jointVector_pair]
  unfold translationWave timePhase
  rw [mul_one]

theorem phase_product (k l x : Momentum) :
    offsetPhase (k-l) x = offsetPhase k x * offsetPhase l (-x) := by
  simp only [offsetPhase,inner_sub_right,inner_neg_left,Complex.ofReal_sub,Complex.ofReal_neg,
    sub_eq_add_neg,inner_add_right,inner_neg_right,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem mesh_ball {E : ℝ} {p : FourMomentum} (hf : ‖p.2‖ ≤ p.1) (h : p.1 ≤ E) :
    p ∈ closedBall (0:FourMomentum) E := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_of_nonneg
    ((norm_nonneg _).trans hf)]
  exact ⟨h,hf.trans h⟩

#print axioms XuGap.finite_mesh
#print axioms XuGap.jointVector_pair
#print axioms XuGap.jointVector_norm
#print axioms XuGap.scaled_phase
#print axioms XuGap.phase_product
#print axioms XuGap.mesh_ball

end XuGap
