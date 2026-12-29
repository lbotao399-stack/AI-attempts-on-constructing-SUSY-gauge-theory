import MovingWords

/-! A Borel graph for the row action at variable rank. Keep the witness
of row-space membership inside the finite-dimensional projection. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open Set

scoped instance fineMeas (n : ℕ) : MeasurableSpace (Fine n) := borel (Fine n)
scoped instance fineBorel (n : ℕ) : BorelSpace (Fine n) := ⟨rfl⟩

variable {n m : ℕ}

/-- p consists of the complete Dirac operator, original observation map
and the given dual column x. The witnesses are the output y, a null
vector z and a dual coefficient w. -/
abbrev Input (n m : ℕ) := DataPair n m × Fine n
abbrev Witness (n m : ℕ) := Fine n × Fine n × Fine m

def Relation (h : ℝ) (p : Input n m) (t : Witness n m) : Prop :=
  p.1.2 t.2.1 = 0 ∧
  (∀ v, ⟪v,t.1⟫_ℂ = ⟪p.1.2 v,t.2.2⟫_ℂ) ∧
  ∀ v, ⟪p.1.1 v,p.1.1 (t.2.1-(p.2-t.1))⟫_ℂ = ((h^2 : ℝ) : ℂ) * ⟪v,p.2-t.1⟫_ℂ

theorem graph_unique {h : ℝ} (hh : 0 < h) (p : Input n m) {s t : Witness n m}
    (hs : Relation h p s) (ht : Relation h p t) : s.1 = t.1 := by
  let y := s.1 - t.1
  let z := s.2.1 - t.2.1
  have hb : p.1.2 z = 0 := by unfold z; rw [map_sub,hs.1,ht.1,sub_self]
  have ho : ⟪z,y⟫_ℂ = 0 := by
    unfold y
    rw [inner_sub_right,hs.2.1,ht.2.1,hb,inner_zero_left,inner_zero_left,sub_self]
  have hz : (s.2.1-(p.2-s.1))-(t.2.1-(p.2-t.1)) = z+y := by
    unfold z y
    abel
  have hy : (p.2-s.1)-(p.2-t.1) = -y := by unfold y; abel
  have e := congrArg₂ (· - ·) (hs.2.2 (z+y)) (ht.2.2 (z+y))
  dsimp only at e
  rw [← inner_sub_right,← map_sub,hz,← mul_sub,← inner_sub_right,hy,inner_neg_right,
    inner_add_left,ho,zero_add,mul_neg] at e
  have ee := congrArg RCLike.re e
  rw [inner_self_eq_norm_sq,map_neg] at ee
  erw [RCLike.re_ofReal_mul,inner_self_eq_norm_sq] at ee
  change ‖p.1.1 (z+y)‖^2 = -(h^2 * ‖y‖^2) at ee
  have hn : ‖y‖^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    rw [mul_zero]
    linarith only [ee,sq_nonneg ‖p.1.1 (z+y)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))))

theorem graph_closed (h : ℝ) {S : Set (Fine n)} (hS : IsClosed S) :
    IsClosed {w : Input n m × Witness n m | Relation h w.1 w.2 ∧ w.2.1 ∈ S} := by
  unfold Relation
  simp only [setOf_and,setOf_forall]
  refine IsClosed.inter ((isClosed_eq ?_ continuous_const).inter
    ((isClosed_iInter fun v => isClosed_eq ?_ ?_).inter
      (isClosed_iInter fun v => isClosed_eq ?_ ?_)))
    (hS.preimage (continuous_fst.comp continuous_snd))
  all_goals fun_prop

theorem graph_projection (h : ℝ) {S : Set (Fine n)} (hS : IsClosed S) :
    MeasurableSet {p : Input n m | ∃ t, Relation h p t ∧ t.1 ∈ S} := by
  have hP (k : ℕ) : ProperSpace (Fine n →L[ℂ] Fine k) := by
    haveI : FiniteDimensional ℂ (Fine n →L[ℂ] Fine k) :=
      FiniteDimensional.of_injective
        (ContinuousLinearMap.coeLM ℂ : (Fine n →L[ℂ] Fine k) →ₗ[ℂ] (Fine n →ₗ[ℂ] Fine k))
        ContinuousLinearMap.coe_injective
    exact FiniteDimensional.proper ℂ _
  haveI := hP n
  haveI := hP m
  let G := {w : Input n m × Witness n m | Relation h w.1 w.2 ∧ w.2.1 ∈ S}
  have hu : IsSigmaCompact (Set.univ : Set (Input n m × Witness n m)) := by
    rw [← Metric.iUnion_closedBall_nat (0 : Input n m × Witness n m)]
    exact isSigmaCompact_iUnion_of_isCompact _ (fun _ => isCompact_closedBall _ _)
  have hs : IsSigmaCompact G := hu.of_isClosed_subset
    (graph_closed h hS) (Set.subset_univ _)
  have he : {p : Input n m | ∃ t, Relation h p t ∧ t.1 ∈ S} = Prod.fst '' G := by
    ext p
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(p,t),ht,rfl⟩
    · rintro ⟨⟨p,t⟩,ht,rfl⟩
      exact ⟨t,ht⟩
  obtain ⟨K,hK,hk⟩ := hs.image continuous_fst
  rw [he,← hk]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

theorem graph_measurable {Ω : Type*} [MeasurableSpace Ω] {h : ℝ} (hh : 0 < h)
    (p : Ω → Input n m) (hp : Measurable p)
    (Y : Ω → Fine n)
    (hy : ∀ ω, ∃ z w, Relation h (p ω) (Y ω,z,w)) :
    Measurable Y := by
  apply measurable_of_isClosed
  intro S hS
  have he : Y ⁻¹' S = p ⁻¹' {v | ∃ t, Relation h v t ∧ t.1 ∈ S} := by
    ext ω
    obtain ⟨z,w,ht⟩ := hy ω
    constructor
    · exact fun hs => ⟨(Y ω,z,w),ht,hs⟩
    · rintro ⟨u,hu,hs⟩
      change Y ω ∈ S
      exact (show Y ω = u.1 from graph_unique hh _ ht hu).symm ▸ hs
  exact he.symm ▸ hp (graph_projection h hS)

#print axioms XuGap.MovingObserver.graph_unique
#print axioms XuGap.MovingObserver.graph_closed
#print axioms XuGap.MovingObserver.graph_projection
#print axioms XuGap.MovingObserver.graph_measurable

end XuGap.MovingObserver
