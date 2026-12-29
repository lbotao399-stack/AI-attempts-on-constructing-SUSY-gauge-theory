import BoostFibres
import OrbitTriple

/-!
# No strictly positive energy eigenprojection

The proof uses the continuous action of a separable covering group.
It does not require a continuous or measurable choice of boost lifts,
a separable Hilbert space, or absolute continuity of the joint measure.
-/
noncomputable section
open Filter Topology Set MeasureTheory TopologicalSpace
namespace XuGap
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]
    (A : LorentzAction S L)

private theorem invAction (a : L) (x : H) :
    (A.motion a).W ((A.motion a⁻¹).W x) = x := by
  rw [← A.product, mul_inv_cancel, A.one]

private theorem tilted_bounded (e : ℝ) (a : L) :
    BoundedSymbol (edgeLevel e ∘ A.momentum a) := by
  refine ⟨(edgeLevel_bounded e).1.comp (A.motion a).continuous.measurable, 1, fun p => ?_⟩
  simp only [Function.comp_apply, edgeLevel]
  split <;> simp

include A in
theorem LorentzAction.no_positive_energy [SeparableSpace L] {e : ℝ} (he : 0 < e) :
    S.read (edgeLevel e) = 0 := by
  let n : Spatial := EuclideanSpace.single 0 (1 : ℝ)
  have hn : ‖n‖ = 1 := by simp [n]
  choose a ha using fun t : ℝ => A.boost n hn (Real.exp t) (Real.exp_pos t)
  let F := fun t : ℝ => edgeLevel e ∘ A.momentum (a t)
  let P := fun t : ℝ => S.read (F t)
  have bf (t : ℝ) : BoundedSymbol (F t) := tilted_bounded A e _
  have contraction (t : ℝ) : ‖P t‖ ≤ 1 := by
    apply S.cost (bf t) 1
    intro p
    simp only [F, Function.comp_apply, edgeLevel]
    split <;> simp
  have drop (r s t : ℝ) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
      P r * P s * P t = 0 := by
    unfold P
    rw [← S.mul (bf r) (bf s), ← S.mul ((bf r).product (bf s)) (bf t), ← S.zero]
    congr 1
    funext p
    simp only [F, Function.comp_apply, ha]
    exact three_boosts he (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_injective.ne hrs) (Real.exp_injective.ne hrt) (Real.exp_injective.ne hst) n p
  ext y
  let x := S.read (edgeLevel e) y
  change x = 0
  have fix : S.read (edgeLevel e) x = x := by
    unfold x
    rw [← ContinuousLinearMap.mul_apply,
      ← S.mul (edgeLevel_bounded e) (edgeLevel_bounded e)]
    have h : (fun p => edgeLevel e p * edgeLevel e p) = edgeLevel e := by
      funext p
      unfold edgeLevel
      split <;> simp
    rw [h]
  let v := fun t => (A.motion (a t)⁻¹).W x
  have fixed (t : ℝ) : P t (v t) = v t := by
    apply (A.motion (a t)).W.injective
    change (A.motion (a t)).W (S.read (edgeLevel e ∘ A.momentum (a t)) (v t)) = _
    rw [← (A.motion (a t)).implement _ (edgeLevel_bounded e)]
    unfold v
    rw [invAction, fix]
  by_contra bad
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr bad
  obtain ⟨r,s,t,hrs,hrt,hst,d₁,d₂⟩ :=
    close_triple _ (A.continuous x) (fun i => (a i)⁻¹) (half_pos hpos)
  have h := three_contractions _ _ _ _ _ _ (contraction r) (contraction s)
    (fixed r) (fixed s) (fixed t) (drop r s t hrs hrt hst)
  have normr : ‖v r‖ = ‖x‖ := (A.motion _).W.norm_map _
  rw [normr] at h
  have hr : dist (v r) (v s) < ‖x‖ / 2 := d₁
  have hs : dist (v s) (v t) < ‖x‖ / 2 := d₂
  linarith

#print axioms XuGap.LorentzAction.no_positive_energy
end XuGap
