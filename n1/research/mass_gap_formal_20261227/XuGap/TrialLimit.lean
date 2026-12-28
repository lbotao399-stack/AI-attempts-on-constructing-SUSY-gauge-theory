import XuGap.TrialCharge

/-!
# Uniform convergence for moving sites

The same transfer cutoff works for a whole open set of separated
positions. The constants in this lemma may depend on the two chosen
approximations and on the external energy.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
  {x y : Spatial} {b : ContDiffBump (0:ℝ)}
  (d : FieldApprox X e r p D) (f : FieldApprox X e r q F)

def siteTrial (S : JointSpectrum H) (e : GapScale)
    (D F : ℝ → H →L[ℂ] H) (c : ℝ) (k : ℕ) (x y : Spatial) :=
  pairTrial S e (S.atSite e x D) (S.atSite e y F) c k

include d f in
theorem FieldApprox.tail (b : ContDiffBump (0:ℝ)) (c : ℝ) :
    ∃ M : ℝ, ∀ x y : Spatial, 6*(r+b.rOut) < ‖y-x‖ → ∀ k,
      dist (siteTrial S e D F c k x y) (S.atPair e x y D F c) ≤ M*(1/2)^k := by
  let m := max d.k f.k
  let C := max d.K f.K
  obtain ⟨u,W,h⟩ := pairCost_exists S m b ((d.growth 0).nonneg.trans (le_max_left _ f.K))
  refine ⟨W*(1+↑⌊c⌋₊)^u,fun x y hs k => ?_⟩
  let A (n : ℕ) : PolynomialPair S e m C b :=
    X.spaced e (d.radius n) (f.radius n) hs
      ((d.growth n).enlarge (le_max_left _ _) (le_max_left _ _))
      ((f.growth n).enlarge (le_max_right _ _) (le_max_right _ _))
  have he := (h.band (D := S.atSite e x D) (F := S.atSite e y F)
    A (d.placed_limit x) (f.placed_limit y) ⌊c⌋₊).2.2 k
  rw [dist_eq_norm] at he
  rw [siteTrial,pairTrial,JointSpectrum.atPair,pairSlice,dist_eq_norm,compressed,compressed,
    ← sub_mul,← mul_sub]
  exact (block_norm _ _ _ (S.cut_band _).contraction (S.cut_band _).contraction).trans he

include d f in
theorem FieldApprox.trials {I : Type} (s : Set I) (x y : I → Spatial)
    (hs : ∀ i ∈ s, 6*(r+b.rOut) < ‖y i-x i‖) (c : ℝ) :
    TendstoUniformlyOn (fun k i => siteTrial S e D F c k (x i) (y i))
      (fun i => S.atPair e (x i) (y i) D F c) atTop s := by
  obtain ⟨W,h⟩ := d.tail f b c
  have ht : Tendsto (fun k : ℕ => W*(1/2)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul W
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  intro i hi
  rw [dist_comm]
  exact (h _ _ (hs i hi) k).trans_lt hk

include d f in
theorem FieldApprox.series (hs : 6*(r+b.rOut) < ‖y-x‖) :
    PairSeries S e (S.atSite e x D) (S.atSite e y F) :=
  fun c _ => (d.trials f (univ : Set Unit) (fun _ => x) (fun _ => y) (fun _ _ => hs) c).tendsto_at
    (mem_univ ())

#print axioms XuGap.FieldApprox.tail
#print axioms XuGap.FieldApprox.trials
#print axioms XuGap.FieldApprox.series

end XuGap
