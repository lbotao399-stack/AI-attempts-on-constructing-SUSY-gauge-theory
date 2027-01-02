import Paper.MoveWeight

/-! # Suppression of simultaneous small plaquette conditions by disjoint changes of variables -/

namespace Paper.Occupied
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

def smallFamily (t : ℝ) (S : Finset (Lattice N)) : Set (GaugeField (N*2)) :=
  {U | ∀ x ∈ S, U ∈ smallAt t x}

theorem smallFamily_closed (t : ℝ) (S : Finset (Lattice N)) :
    IsClosed (smallFamily t S) := by
  unfold smallFamily
  simp only [Set.setOf_forall,Set.setOf_mem_eq]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => smallAt_closed t x

/-- Translate into the complement of the new condition while preserving
all the earlier conditions. The density may vanish. -/
theorem move_set {s t q : ℝ} (p : 0 < t) (v : size (arc 0 s) = 3*t)
    (S : Finset (Lattice N)) {x : Lattice N} (a : x ∉ S)
    {W : GaugeField (N*2) → ℝ} (n : ∀ U, 0 ≤ W U)
    (b : Integrable W (gaugeMeasure (N*2)))
    (d : ∀ U ∈ smallAt t x, q * W U ≤ W (move x s U)) :
    (1+q) * (∫ U in smallFamily t (insert x S), W U ∂gaugeMeasure (N*2)) ≤
      ∫ U in smallFamily t S, W U ∂gaugeMeasure (N*2) := by
  let A := smallFamily t (insert x S)
  let B := smallFamily t S
  have e : A ⊆ B := fun _ h y hy => h y (Finset.mem_insert_of_mem hy)
  have z (U) (h : U ∈ A) : U ∈ smallAt t x := h _ (Finset.mem_insert_self ..)
  have h : A ⊆ move x s ⁻¹' (B \ A) := by
    intro U hu
    refine ⟨fun y hy => (smallAt_unchanged (show x ≠ y by
      rintro rfl; exact a hy) s t U).mpr (e hu y hy),?_⟩
    exact fun r => move_leaves p v x (z U hu) (z _ r)
  have k : Integrable (fun U => W (move x s U)) (gaugeMeasure (N*2)) :=
    (move_preserves x s).integrable_comp_of_integrable b
  have m := (smallFamily_closed t (insert x S)).measurableSet
  have w : q * (∫ U in A, W U ∂gaugeMeasure (N*2)) ≤
      ∫ U in B \ A, W U ∂gaugeMeasure (N*2) := by
    rw [← integral_const_mul,← (move_preserves x s).setIntegral_preimage_emb
      (move_embedding x s) W (B \ A)]
    apply (setIntegral_mono_on (b.const_mul q).integrableOn
      (show IntegrableOn (fun U => W (move x s U)) A (gaugeMeasure (N*2)) from
        k.integrableOn) m (fun U hu => d U (z U hu))).trans
    refine setIntegral_mono_set k.integrableOn ?_ ?_
    · exact ae_of_all _ (fun U => n (move x s U))
    exact ae_of_all _ (fun U => show U ∈ A → U ∈ move x s ⁻¹' (B \ A) from fun r => h r)
  rw [setIntegral_sdiff m b.integrableOn e] at w
  rw [add_mul,one_mul,add_comm]
  exact le_sub_iff_add_le.mp w

/-- The estimate holds for every prescribed subset of the matter sites.
No factorization of the field distribution is needed. -/
theorem smallFamily_cost {s t q : ℝ} (p : 0 < t) (v : size (arc 0 s) = 3*t) (hq : 0 ≤ q)
    {W : GaugeField (N*2) → ℝ} (n : ∀ U, 0 ≤ W U)
    (b : Integrable W (gaugeMeasure (N*2)))
    (d : ∀ x, ∀ U ∈ smallAt t x, q * W U ≤ W (move x s U)) (S : Finset (Lattice N)) :
    (1+q)^S.card * (∫ U in smallFamily t S, W U ∂gaugeMeasure (N*2)) ≤
      ∫ U, W U ∂gaugeMeasure (N*2) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul,
      show smallFamily t (∅ : Finset (Lattice N)) = Set.univ by ext U; simp [smallFamily],
      setIntegral_univ]
  | @insert x S hx ih =>
    rw [Finset.card_insert_of_notMem hx,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (move_set p v S hx n b (d x)) (by positivity)).trans ih

theorem small_hard_cost {s t q : ℝ} (p : 0 < t) (v : size (arc 0 s) = 3*t) (hq : 0 ≤ q)
    {W : GaugeField (N*2) → ℝ} (n : ∀ U, 0 ≤ W U)
    (b : Integrable W (gaugeMeasure (N*2)))
    (d : ∀ x, ∀ U ∈ smallAt t x, q * W U ≤ W (move x s U)) :
    (1+q)^(N.val^4) * (∫ U in hardSet (N*2) t, W U ∂gaugeMeasure (N*2)) ≤
      ∫ U, W U ∂gaugeMeasure (N*2) := by
  have e := smallFamily_cost p v hq n b d Finset.univ
  rw [Finset.card_univ,show Fintype.card (Lattice N) = N.val^4 by
    change Fintype.card (Fin 4 → ZMod N.val) = _
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]] at e
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) e
  refine setIntegral_mono_set b.integrableOn (ae_of_all _ n) ?_
  exact ae_of_all _ fun U hu x _ => hard_smallAt hu x

/-- Nonnegative factors can depend on all the retained transports and
all the field-strength plaquettes. Require only invariance under the
translations used here and integrability of the product. -/
theorem weighted_cost {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ β t : ℝ, 0 ≤ β → 0 < t → t ≤ r →
    ∀ N : ℕ+, ∀ A : GaugeField (N*2) → ℝ,
      (∀ U, 0 ≤ A U) → (∀ x s U, A (move x s U) = A U) →
      Integrable (fun U => wilsonWeight β c U * A U) (gaugeMeasure (N*2)) →
      (1 + Real.exp (-(48*β*t^2))/64)^(N.val^4) *
        (∫ U in hardSet (N*2) t, wilsonWeight β c U * A U ∂gaugeMeasure (N*2)) ≤
        ∫ U, wilsonWeight β c U * A U ∂gaugeMeasure (N*2) := by
  obtain ⟨r,u,k⟩ := cutoff_ratio hc
  refine ⟨min (r/4) (2/3),by positivity,fun β t p v w N A a h f => ?_⟩
  obtain ⟨s,z⟩ := arc_choice v (by linarith only [(le_min_iff.mp w).2])
  have b : 4*t ≤ r := by linarith only [(le_min_iff.mp w).1]
  apply small_hard_cost v z (by positivity : 0 ≤ Real.exp (-(48*β*t^2))/64)
    (fun U => mul_nonneg (Wilson.nonnegative hc.nonneg _ U) (a U)) f
  intro x U j
  rw [h,← mul_assoc,show Real.exp (-(48*β*t^2))/64 =
      (Real.exp (-(8*β*t^2))/2)^6 by
    rw [div_pow,← Real.exp_nat_mul]; norm_num; ring_nf]
  exact mul_le_mul_of_nonneg_right
    (move_weight hc p v (fun _ _ m n => k _ _ (m.trans b) (n.trans b)) z x j) (a U)

end
end Paper.Occupied
