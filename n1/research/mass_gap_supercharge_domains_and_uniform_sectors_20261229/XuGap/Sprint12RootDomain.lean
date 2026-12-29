import XuGap.Sprint12RootOperator

/-!
# Domain and square of the physical half-power

The common domain, including its norm, and the operator square are proved
by exhaustion on one resolution. No regularity of a charge product on the
entire form domain is asserted.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.Sprint12
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : JointSpectrum H) (S : Superalgebra T.resolution.smooth)
  (g : IsTranslationGenerator T 0 (S.P 0))

theorem rootCost (x : H) (n : ℕ) : ‖rootCut T n x‖^2 = cutEnergy S g.cutoff x n := by
  rw [cutMoment T S g, ← inner_self_eq_norm_sq (𝕜 := ℂ),rootHermitian,rootSquare]
  rfl

theorem rootDist (x : H) {n m : ℕ} (h : n ≤ m) :
    dist (rootCut T m x) (rootCut T n x) ^ 2 =
      ‖rootCut T m x‖^2 - ‖rootCut T n x‖^2 := by
  have eq : ⟪rootCut T m x,rootCut T n x⟫_ℂ = ⟪rootCut T n x,rootCut T n x⟫_ℂ := by
    calc
      _ = ⟪rootCut T m x,T.cut n (rootCut T n x)⟫_ℂ := by rw [rootCompress, min_self]
      _ = _ := by rw [← (T.cut_band n).hermitian, rootCompress, min_eq_left h]
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), eq, inner_self_eq_norm_sq]
  ring

theorem rootCauchy [CompleteSpace H] {x : H} (h : Form S g.cutoff x) :
    CauchySeq (fun n => rootCut T n x) := by
  obtain ⟨y,hy⟩ := (columnDomain S g.cutoff x).mpr h
  have hc := (formLimit S g.cutoff hy).cauchySeq
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hc (ε^2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  rw [Real.dist_eq] at a
  have e := (le_abs_self _).trans_lt a
  have b : dist (rootCut T n x) (rootCut T N x) ^ 2 < ε^2 := by
    rw [rootDist T x hn,rootCost T S g,rootCost T S g]
    exact e
  exact lt_of_not_ge fun t => (not_le.mpr b) (pow_le_pow_left₀ he.le t 2)

theorem halfDomain [CompleteSpace H] (x : H) :
    x ∈ (half T).domain ↔ Form S g.cutoff x := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨‖y‖^2,fun n => ?_⟩
    rw [← rootCost T S g, ← (halfGraph T x y).mp hy]
    exact pow_le_pow_left₀ (norm_nonneg _) (g.cutoff.core_contract (Nat.cast_nonneg n) y) 2
  intro hx
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (rootCauchy T S g hx)
  refine ⟨y, (halfGraph T x y).mpr fun n => ?_⟩
  apply tendsto_nhds_unique ((T.cut n).continuous.continuousAt.tendsto.comp hy)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  change rootCut T n x = T.cut n (rootCut T m x)
  rw [rootCompress, min_eq_left hm]

include g in
theorem commonDomain [CompleteSpace H] (x : H) :
    ((∀ k, x ∈ (op (realQ S k)).closure.domain) ↔ x ∈ (half T).domain) ∧
    ((∀ i, x ∈ (op (S.Q i)).closure.domain ∧ x ∈ (op (S.Q i)).closure.adjoint.domain) ↔
      x ∈ (half T).domain) ∧ (x ∈ (half T).domain ↔ moment T x ≠ ⊤) := by
  simp_rw [fun i => (chiralAdjoints S g.cutoff i).1, halfDomain T S g]
  exact ⟨realDomain S g.cutoff x,chiralDomain S g.cutoff x,finite_iff T S g x⟩

include g in
theorem halfCost [CompleteSpace H] {x z : H} {y : Index → H}
    (hy : column S x y) (hz : (x,z) ∈ (half T).graph) :
    (∑ k, ‖y k‖^2) = 8 * ‖z‖^2 := by
  have ht := (formLimit S g.cutoff hy)
  have a : Tendsto (cutEnergy S g.cutoff x) atTop (𝓝 (‖z‖ ^ 2)) := by
    refine ((T.cut_tendsto z).norm.pow 2).congr' ?_
    filter_upwards with n
    rw [(halfGraph T x z).mp hz n, rootCost T S g]
  have eq := tendsto_nhds_unique ht a
  linarith

theorem energyPair : Pair g.cutoff (S.P 0) (S.P 0) := by
  have fixed (n : ℕ) (x : H) :
      T.cut n (S.P 0 (cut g.cutoff n x)) = (S.P 0 (cut g.cutoff n x) : H) := by
    rw [timeOnCut T S g, ← ContinuousLinearMap.mul_apply, T.cut_HP, min_self]
  refine ⟨S.dense,?_,fixed,fixed⟩
  intro u v
  have left : Tendsto (fun n : ℕ => ⟪T.cut n (S.P 0 u),(v : H)⟫_ℂ) atTop
      (𝓝 ⟪S.P 0 u,v⟫_ℂ) := (T.cut_tendsto _).inner tendsto_const_nhds
  have right : Tendsto (fun n : ℕ => ⟪(u : H),T.cut n (S.P 0 v)⟫_ℂ) atTop
      (𝓝 ⟪u,S.P 0 v⟫_ℂ) := tendsto_const_nhds.inner (T.cut_tendsto _)
  refine tendsto_nhds_unique (left.congr' ?_) right
  filter_upwards with n
  rw [g.energy n (Nat.cast_nonneg n),g.energy n (Nat.cast_nonneg n),
    ← rootSquare, ← rootSquare, rootHermitian,rootHermitian]

variable [CompleteSpace H]
include g

theorem energyGraph (x z : H) :
    (x,z) ∈ (op (S.P 0)).closure.graph ↔ ∀ n : ℕ, T.cut n z = T.HP n x := by
  rw [(energyPair T S g).graph_iff]
  simp_rw [timeOnCut T S g]

/-- Equality of graphs, hence also equality of the operator domains. -/
theorem halfSquare (x z : H) :
    (∃ y, (x,y) ∈ (half T).graph ∧ (y,z) ∈ (half T).graph) ↔
      (x,z) ∈ (op (S.P 0)).closure.graph := by
  rw [energyGraph T S g]
  constructor
  · rintro ⟨y,hx,hy⟩ n
    rw [(halfGraph T _ _).mp hy n, ← rootSquare, ← (halfGraph T _ _).mp hx n,
      rootCutProject, min_self]
  intro h
  have hx : Form S g.cutoff x := by
    refine ⟨‖x‖ * ‖z‖, fun n => ?_⟩
    rw [cutMoment T S g, ← h]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (g.cutoff.core_contract (Nat.cast_nonneg n) z) (norm_nonneg _)))
  obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp ((halfDomain T S g x).mpr hx)
  refine ⟨y,hy,(halfGraph T _ _).mpr fun n => ?_⟩
  rw [h n, ← rootSquare, ← (halfGraph T _ _).mp hy n, rootCutProject, min_self]

end XuGap.Sprint12

#print axioms XuGap.Sprint12.rootCost
#print axioms XuGap.Sprint12.rootDist
#print axioms XuGap.Sprint12.rootCauchy
#print axioms XuGap.Sprint12.halfDomain
#print axioms XuGap.Sprint12.commonDomain
#print axioms XuGap.Sprint12.halfCost
#print axioms XuGap.Sprint12.energyPair
#print axioms XuGap.Sprint12.energyGraph
#print axioms XuGap.Sprint12.halfSquare
