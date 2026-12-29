import EnergyPair.Physical
import XuGap.UniformDamping

/-!
# Construct the bounded remainder from scalar tests

A bound on each pair of finite linear combinations of spectator words,
in the indicated weighted Hilbert norms, suffices. In this version the
data do not include an operator on the Hilbert space. The conclusion
recovers one common operator at the input order and with the input bound.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

variable {A : ℕ → CoreField J.resolution.smooth} {k m : ℕ} {K b : ℝ}
    {P : ℝ → H →L[ℂ] H} {a : V} {R : H →L[ℂ] H}

/-- The tests are combinations before the estimate, not separate
estimates on each generator with uncontrolled coefficient sums. -/
def wordBound (C : MultipletChart Z F) (A : ℕ → CoreField J.resolution.smooth)
    (a : V) (m : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x ∈ Submodule.span ℂ (range Z.euclideanWord),
  ∀ y ∈ Submodule.span ℂ (range Z.euclideanWord),
    ∃ z : ℂ, Tendsto (fun n =>
      ⟪(J.buffered x : H),((A n).act (J.buffered y) : H)⟫_ℂ) atTop (𝓝 z) ∧
      ‖z - C.point a (J.buffered x) (J.buffered y)‖ ≤
        ‖heat J m x‖ * (b * ‖heat J m y‖)

theorem controlled_heat (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    (w : wordBound C A a m b) (u v : H) :
    ‖⟪u,heatLimit J P v⟫_ℂ - C.point a (J.buffered u) (J.buffered v)‖ ≤
      ‖heat J m u‖ * (b * ‖heat J m v‖) := by
  obtain ⟨x,hx,xt⟩ := mem_closure_iff_seq_limit.mp (Z.euclidean_total u)
  obtain ⟨y,hy,yt⟩ := mem_closure_iff_seq_limit.mp (Z.euclidean_total v)
  have pt : Tendsto (fun n => C.point a (J.buffered (x n)) (J.buffered (y n)))
      atTop (𝓝 (C.point a (J.buffered u) (J.buffered v))) :=
    (J.buffered_form (Z.fields.form (C.label false a)) 0 xt yt).add
      (J.buffered_form (Z.fields.form (C.label true a)) 0 xt yt)
  have left := xt.inner (𝕜 := ℂ) (((heatLimit J P).continuous.tendsto _).comp yt)
  have ax := (((heat J m).continuous.tendsto _).comp xt).norm
  have ay := (((heat J m).continuous.tendsto _).comp yt).norm
  apply le_of_tendsto_of_tendsto (left.sub pt).norm (ax.mul (ay.const_mul b))
  filter_upwards with n
  obtain ⟨z,hz,h⟩ := w.2 _ (hx n) _ (hy n)
  have e : ⟪x n,heatLimit J P (y n)⟫_ℂ = z :=
    tendsto_nhds_unique (entry_limit (product_limit g lim) _ _)
      (hz.congr' (Eventually.of_forall fun j => (product_entry J (A j) _ _).symm))
  rw [← e] at h
  exact h

omit [CompleteSpace H] in
theorem scalar_bound (D : H →L[ℂ] H) (hb : 0 ≤ b)
    (h : ∀ x y, ‖⟪x,D y⟫_ℂ‖ ≤ ‖x‖ * (b * ‖y‖)) : ‖D‖ ≤ b := by
  refine D.opNorm_le_bound hb (fun y => ?_)
  by_cases e : D y = 0
  · rw [e,norm_zero]
    exact mul_nonneg hb (norm_nonneg _)
  have h₀ : 0 < ‖D y‖ := norm_pos_iff.mpr e
  apply le_of_mul_le_mul_left _ h₀
  have q := h (D y) y
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _),sq] at q
  exact q

theorem controlled_cut (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    (w : wordBound C A a m b) {c : ℝ} (hc : 0 < c) :
    ‖J.lower m (P c - C.full a c)‖ ≤ b := by
  apply scalar_bound _ w.1
  intro x y
  have h := controlled_heat C g lim w (J.read (undoBuffer c) (J.damp m x))
    (J.read (undoBuffer c) (J.damp m y))
  rw [recover_corner g lim,J.buffered_cut,J.buffered_cut,undo_damped,undo_damped,
    ← origin_cut C a hc] at h
  rw [J.lower_eq,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← damp_hermitian,ContinuousLinearMap.sub_apply,inner_sub_right]
  have q (v : H) : ‖J.cut c v‖ ≤ ‖v‖ :=
    ((J.cut c).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (J.cut_band c).contraction)
  exact h.trans (mul_le_mul (q x) (mul_le_mul_of_nonneg_left (q y) w.1)
    (mul_nonneg w.1 (norm_nonneg _)) (norm_nonneg _))

theorem sampled_kernel (w : Sampled A P) (a : V) (m : ℕ) (b : ℝ) :
    (∀ n, ‖J.dampedCut m (P - C.full a) n‖ ≤ b) ↔
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c → P c - C.full a c = J.restore m R c := by
  have lim := w.2
  have h : CoherentSlice J physicalUnit (P - C.full a) := by
    intro c d hc hd
    simp only [Pi.sub_apply,compressed,mul_sub,sub_mul]
    exact congrArg₂ (· - ·) (coherent_of_limit A lim hc hd) (origin_coherent C a hc hd)
  constructor
  · intro u
    obtain ⟨R,hR,e⟩ := (CoherentSlice.kernel_iff h).mp u
    refine ⟨R,⟨hR,fun c hc => (e c hc).symm⟩,?_⟩
    rintro Q ⟨_,t⟩
    exact J.restore_ext m (fun c hc => (t c hc).symm.trans (e c hc).symm)
  rintro ⟨R,⟨hR,e⟩,_⟩
  exact (CoherentSlice.kernel_iff h).mpr ⟨R,hR,fun c hc => (e c hc).symm⟩

theorem common_kernel (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    (w : wordBound C A a m b) :
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c → P c - C.full a c = J.restore m R c := by
  apply (sampled_kernel C (A := A) (P := P) ⟨⟨k,K,g⟩,lim⟩ a m b).mp
  exact fun n => controlled_cut C g lim w (by positivity : 0 < 1+(n:ℝ))

variable {x y : Spatial} {p q : Bool} {u v : V} {r σ : ℝ}

/-- The statement in physical variables with no bounded kernel in the
hypotheses and no limit of independently cut factors. -/
def scalarData (C : MultipletChart Z F) (x y : Spatial) (u v : V) (r : ℝ)
    (a : V) (m : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ r • x ≠ r • y ∧ ∃ p q, SingleParity F p u ∧ SingleParity F q v ∧
    ∀ l ∈ Submodule.span ℂ (range Z.euclideanWord),
    ∀ k ∈ Submodule.span ℂ (range Z.euclideanWord),
    ∃ (W : Offset → ℂ) (U : Set Offset), U ∈ 𝓝 0 ∧ ContinuousOn W U ∧
      ‖W 0 - C.point a (J.buffered l) (J.buffered k)‖ ≤
        ‖heat J m l‖ * (b * ‖heat J m k‖) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ f : ContDiffBump (0:Momentum), f.rOut < ε →
        ⟪(J.buffered l : H),((compactField C p u (r • x) f).act
          ((compactField C q v (r • y) f).act (J.buffered k)) : H)⟫_ℂ =
          doubleAverage f W

theorem scalar_identification (h : scalarData C x y u v r a m b) :
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c →
      C.linePair physicalUnit x y u v r c - C.full a c = J.restore m R c := by
  obtain ⟨hb,hne,p,q,hu,hv,h⟩ := h
  obtain ⟨s,hs,f,hf⟩ := spaced_family hne
  obtain ⟨k,K,g⟩ := ordered_growth C hu hv hs hf
  apply common_kernel C g (ordered_limit C hu hv hs hf)
  refine ⟨hb,?_⟩
  intro l hl i hi
  obtain ⟨W,U,hU,hW,e,ε,hε,hbump⟩ := h l hl i hi
  refine ⟨W 0,?_,e⟩
  refine (double_limit hs hU hW).congr' ?_
  filter_upwards [(shortBump_limit hs).eventually (gt_mem_nhds hε)] with n hn
  rw [ordered_compact]
  exact (hbump _ hn).symm

#print axioms XuGap.EnergyPair.wordBound
#print axioms XuGap.EnergyPair.controlled_heat
#print axioms XuGap.EnergyPair.scalar_bound
#print axioms XuGap.EnergyPair.controlled_cut
#print axioms XuGap.EnergyPair.sampled_kernel
#print axioms XuGap.EnergyPair.common_kernel
#print axioms XuGap.EnergyPair.scalarData
#print axioms XuGap.EnergyPair.scalar_identification

end XuGap.EnergyPair
