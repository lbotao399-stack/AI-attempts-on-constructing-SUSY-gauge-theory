import LatticeDag.XiSymmetry
import LatticeDag.Split.Charges.Tube2

/-!
# From the total variation of the lattice words to the vacuum expectation values

`Xi.total_of_ordered` goes from the operators to the Euclidean functional. This is the other direction: if the total variation of every separated
word is 0 in the Euclidean functional, then it is 0 for the expectation values at real points.
-/

noncomputable section

open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Action

open LatticeDag.Xi LatticeDag.FieldNodes

/-- A continuous function whose integrals against separated products of tests vanish is zero at different points. -/
theorem zero_of_smear {k : ℕ} {D : (Fin k → E4) → ℂ} (hD : ContinuousOn D {x | Injective x})
    (z : ∀ f : Fin k → Test, Sp f → ∫ x : Fin k → E4, D x * ∏ j, f j (x j) = 0) {x₀ : Fin k → E4} (hx : Injective x₀) : D x₀ = 0 := by
  by_contra v0
  have ev : ∀ᶠ x in 𝓝 x₀, Injective x ∧ ‖D x - D x₀‖ < ‖D x₀‖ / 2 :=
    (show ∀ᶠ x in 𝓝 x₀, Injective x from (injective_open k).mem_nhds hx).and
      ((((hD.continuousAt ((injective_open k).mem_nhds hx)).sub continuousAt_const).norm.eventually_lt continuousAt_const
        (by simpa using v0)))
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.1 ev
  have cl : ∀ x : Fin k → E4, (∀ j, dist (x j) (x₀ j) ≤ ε / 2) → Injective x ∧ ‖D x - D x₀‖ < ‖D x₀‖ / 2 :=
    fun x hx => ball ((dist_pi_le_iff (by positivity)).2 hx |>.trans_lt (by linarith))
  let b (j : Fin k) : ContDiffBump (x₀ j) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have bc (j) : HasCompactSupport fun y => ((b j y : ℝ) : ℂ) := (b j).hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  let h (j : Fin k) : Test := (bc j).toSchwartzMap (Complex.ofRealCLM.contDiff.comp ((b j).contDiff (n := ⊤)))
  have hb (j y) : h j y = ((b j y : ℝ) : ℂ) := rfl
  have fs (j) : tsupport (h j) ⊆ Metric.closedBall (x₀ j) (ε / 2) := by
    have : tsupport (h j) ⊆ tsupport (b j) := closure_mono fun x hx => by
      intro q; exact hx (by rw [hb, q, ofReal_zero])
    rwa [(b j).tsupport_eq] at this
  have sf : Sp h := by
    refine ⟨bc, fun i j n => Set.disjoint_left.2 fun y hi hj => ?_⟩
    have := (cl (update (update x₀ i y) j y) fun a => ?_).1
    · refine n (this ?_); rw [update_of_ne n, update_self, update_self]
    · by_cases q : a = j
      · subst q; rw [update_self]; exact fs a hj
      · rw [update_of_ne q]
        by_cases q' : a = i
        · subst q'; rw [update_self]; exact fs a hi
        · rw [update_of_ne q', dist_self]; positivity
  have pr (x : Fin k → E4) : ∏ j, h j (x j) = ((∏ j, b j (x j) : ℝ) : ℂ) := by simp only [hb, Complex.ofReal_prod]
  have z' := z h sf
  simp only [pr] at z'
  refine v0 (peak volume (f := D) (φ := fun x => ∏ j, b j (x j)) (fun x => Finset.prod_nonneg fun j _ => (b j).nonneg)
    (Integrable.fintype_prod fun j => (b j).integrable) ?_ ?_ (fun x hx => ?_) z')
  · simp only [← pr]
    have c : ContinuousOn (fun x : Fin k → E4 => D x * ∏ j, h j (x j)) (box h) :=
      (hD.mono (box_inj sf)).mul (prod_smooth h).continuous.continuousOn
    exact (c.integrableOn_compact (box_compact sf)).integrable_of_forall_not_mem_eq_zero fun x hx => by rw [prod_out hx, mul_zero]
  · rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin k) (E := fun _ => E4) (fun j y => b j y)]
    exact Finset.prod_pos fun j _ => (b j).integral_pos
  · refine (cl x fun j => ?_).2.le
    have : x j ∈ Function.support (b j) := (Finset.prod_ne_zero_iff.mp hx) j (Finset.mem_univ j)
    rw [(b j).support_eq] at this
    exact (Metric.mem_ball.1 this).le

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

/-- **The total variation of the expectation values is zero** if it is zero in the Euclidean functional. -/
theorem vev_of_total (B : Built S G o M) (cl : Clauses M.T (kernelOf G M B.onto)) {ω : Word M.T.L → ℂ} (r : Rep (kernelOf G M B.onto) ω)
    {δ : Module.End ℂ M.T.L} (hω : ∀ w, SepA (tests w) → varied δ ω [] w = 0) :
    ∀ l : Word M.T.L, (∀ p ∈ l, HasCompactSupport p.2) → varied δ (vev M.T) [] l = 0 := by
  intro l hl
  obtain ⟨k, w, rfl⟩ : ∃ (k : ℕ) (w : Fin k → M.T.L × Test), l = List.ofFn w := ⟨l.length, l.get, (List.ofFn_get l).symm⟩
  have hc (j) : HasCompactSupport (w j).2 := hl _ (List.mem_ofFn.2 ⟨j, rfl⟩)
  let V := fun j => (w j).1
  -- the kernel of the total variation vanishes at different points
  have ker0 : ∀ x : Fin k → E4, Injective x → kerVaried M.T (kernelOf G M B.onto) δ k x V = 0 := by
    intro x hx
    refine zero_of_smear (D := fun x => kerVaried M.T (kernelOf G M B.onto) δ k x V) ?_ (fun f sf => ?_) hx
    · simp only [kerVaried_apply]
      exact continuousOn_finset_sum _ fun a _ => (cl.smooth k _).continuousOn
    · have h1 := hω (List.ofFn fun j => (V j, f j)) ((sepA_tests _).2 sf)
      rw [varied_ofFn] at h1
      simp only [List.nil_append] at h1
      simp only [kerVaried_apply, Finset.sum_mul]
      rw [integral_finset_sum _ fun a _ => dens_integrable cl _ sf, ← h1]
      exact Finset.sum_congr rfl fun a _ => (r k (fun b => (varTuple M.T δ V a b, f b)) sf).symm
  choose U hU using fun a b => B.onto (varTuple M.T δ V a b)
  let Wsum : (Fin k → Fin 4 → ℂ) → ℂ := fun z => ∑ a : Fin k, M.W k (U a) z
  have hdiff : DifferentiableOn ℂ Wsum (tube k) := DifferentiableOn.sum fun a _ => (B.continues k (U a)).1
  have W0 : Set.EqOn Wsum 0 (tube k) := by
    refine tube_of_euclid hdiff fun x hx => ?_
    have inj : Injective x := fun a b e => by
      by_contra n
      rcases lt_or_gt_of_ne n with lt | lt <;> exact (hx _ _ lt).ne (by rw [e])
    rw [← ker0 x inj, kerVaried_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [B.value k (U a) x hx, ← kernel_read B inj (U a)]
    congr 1; funext b; exact hU a b
  have hint : ∀ (a : Fin k) {ε : ℝ}, 0 < ε → Integrable fun y : Fin k → E4 => M.W k (U a) (pt y (ε * I)) * ∏ j, (w j).2 (y j) := by
    intro a ε hε
    refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_ ?_) (HasCompactSupport.mul_left ?_)
    · exact (B.continues k (U a)).1.continuousOn.comp_continuous (pt_cont.comp (f := fun y : Fin k → E4 => (y, (ε * I : ℂ))) (by fun_prop))
        fun y => pt_mem y (by simpa [upper] using hε)
    · exact continuous_finset_prod _ fun j _ => (w j).2.continuous.comp (continuous_apply j)
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j => (hc j).isCompact)
        fun y hy j _ => subset_tsupport _ fun h' => hy ?_
      exact Finset.prod_eq_zero (Finset.mem_univ j) h'
  have lim : Tendsto (fun ε : ℝ => ∑ a : Fin k, ∫ y : Fin k → E4, M.W k (U a) (pt y (ε * I)) * ∏ j, (w j).2 (y j)) (𝓝[>] 0)
      (𝓝 (∑ a : Fin k, vev M.T (List.ofFn fun b => (varTuple M.T δ V a b, (w b).2)))) := by
    refine tendsto_finset_sum _ fun a _ => ?_
    have ca := (B.continues k (U a)).2 (fun j => (w j).2) hc
    simp only [hU a] at ca
    convert ca using 2 with ε
    · congr 1; funext y; congr 2; funext j μ
      by_cases hμ : μ = 0 <;> simp [pt, hμ] <;> ring
    · simp [vev, List.map_ofFn, Function.comp_def]
  rw [varied_ofFn]
  simp only [List.nil_append]
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_finset_sum _ fun a _ => hint a hε, eq_comm]
  have e0 : ∀ y : Fin k → E4, ∑ a, M.W k (U a) (pt y (ε * I)) * ∏ j, (w j).2 (y j) = 0 := fun y => by
    have := W0 (pt_mem y (w := (ε * I : ℂ)) (by simpa [upper] using hε))
    rw [← Finset.sum_mul]
    simp only [Wsum, Pi.zero_apply] at this
    rw [this, zero_mul]
  simp only [e0, integral_zero]

end LatticeDag.Action
