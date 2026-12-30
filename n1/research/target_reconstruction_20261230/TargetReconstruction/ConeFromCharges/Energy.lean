import TargetReconstruction.ConeFromCharges.Smear

/-!
# Positive momentum on the domain gives a positive averaged momentum

`Gen U b ψ x` says that `x` is the derivative of `t ↦ U(t b) ψ` at zero. If the momentum in the direction `b` has a nonnegative expectation on
the dense invariant domain, then `Re ⟪∫₀ˢ U(tb)ψ dt, -i (U(sb)ψ - ψ)⟫` is nonnegative for every vector.
-/

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Cone
open MeasureTheory Filter Complex Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : Space → H ≃ₗᵢ[ℂ] H}

/-- The vector `x` is the derivative of `t ↦ U(t b) ψ` at zero. -/
def Gen (U : Space → H ≃ₗᵢ[ℂ] H) (b : Space) (ψ x : H) : Prop := HasDerivAt (fun t : ℝ => U (t • b) ψ) x 0

theorem continuous_line (b : Space) : Continuous fun t : ℝ => t • b := continuous_id.smul continuous_const

theorem Gen.smul {b : Space} {ψ x : H} (hx : Gen U b ψ x) (r : ℝ) : Gen U (r • b) ψ (r • x) := by
  have d : HasDerivAt (fun t : ℝ => t * r) r 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
  have hx' : HasDerivAt (fun t : ℝ => U (t • b) ψ) x ((fun t : ℝ => t * r) 0) := by
    simp only [zero_mul]
    exact hx
  have k := hx'.scomp (0 : ℝ) d
  refine k.congr_of_eventuallyEq (.of_forall fun t => ?_)
  change U (t • r • b) ψ = U ((t * r) • b) ψ
  rw [smul_smul]

theorem Gen.add (h : Rep U) {b c : Space} {ψ x y : H} (hx : Gen U b ψ x) (hy : Gen U c ψ y) : Gen U (b + c) ψ (x + y) := by
  unfold Gen at hx hy ⊢
  rw [hasDerivAt_iff_tendsto_slope_zero] at hx hy ⊢
  have u0 : ∀ v : Space, U ((0 : ℝ) • v) ψ = ψ := fun v => by rw [zero_smul, h.zero_apply]
  simp only [zero_add, u0] at hx hy ⊢
  have m : Tendsto (fun t : ℝ => U (t • b) (t⁻¹ • (U (t • c) ψ - ψ))) (𝓝[≠] 0) (𝓝 y) := by
    have k : Tendsto (fun t : ℝ => U (t • b) y) (𝓝[≠] 0) (𝓝 y) := by
      have k' := ((h.cont y).comp (continuous_line b)).tendsto 0
      simp only [Function.comp_apply, zero_smul, h.zero_apply] at k'
      exact k'.mono_left nhdsWithin_le_nhds
    have n : Tendsto (fun t : ℝ => ‖t⁻¹ • (U (t • c) ψ - ψ) - y‖ + ‖U (t • b) y - y‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hy).add (tendsto_iff_norm_sub_tendsto_zero.1 k)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) n)
    have e : U (t • b) (t⁻¹ • (U (t • c) ψ - ψ)) - y =
        U (t • b) (t⁻¹ • (U (t • c) ψ - ψ) - y) + (U (t • b) y - y) := by
      rw [map_sub (U (t • b)) (t⁻¹ • (U (t • c) ψ - ψ)) y]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [LinearIsometryEquiv.norm_map]
  refine (hx.add m).congr fun t => ?_
  have r : U (t • b) (t⁻¹ • (U (t • c) ψ - ψ)) = t⁻¹ • (U (t • b) (U (t • c) ψ) - U (t • b) ψ) := by
    rw [← map_sub]
    exact ((tr U (t • b)).restrictScalars ℝ).map_smul t⁻¹ (U (t • c) ψ - ψ)
  rw [r, ← smul_add, smul_add t b c, h.add_apply]
  congr 1
  abel

/-- The derivative along the flow. -/
theorem Gen.flow (h : Rep U) {b : Space} {ψ x : H} (hx : Gen U b ψ x) (t : ℝ) :
    HasDerivAt (fun r : ℝ => U (r • b) ψ) (U (t • b) x) t := by
  have hx' : HasDerivAt (fun r : ℝ => U (r • b) ψ) x (t - t) := by
    rw [sub_self]
    exact hx
  have k := (((tr U (t • b)).restrictScalars ℝ).hasFDerivAt (x := U ((t - t) • b) ψ)).comp_hasDerivAt t (hx'.comp_sub_const t t)
  refine k.congr_of_eventuallyEq (.of_forall fun r => ?_)
  change U (r • b) ψ = U (t • b) (U ((r - t) • b) ψ)
  rw [← h.add_apply, ← add_smul, add_sub_cancel]

/-- The derivative of a translated vector. -/
theorem Gen.translate (h : Rep U) {b : Space} {ψ x : H} (hx : Gen U b ψ x) (t : ℝ) : Gen U b (U (t • b) ψ) (U (t • b) x) := by
  have k := (((tr U (t • b)).restrictScalars ℝ).hasFDerivAt (x := U ((0 : ℝ) • b) ψ)).comp_hasDerivAt 0 hx
  refine k.congr_of_eventuallyEq (.of_forall fun r => ?_)
  change U (r • b) (U (t • b) ψ) = U (t • b) (U (r • b) ψ)
  rw [← h.add_apply, ← h.add_apply, add_comm]

/-- The graph of the derivative on the domain. -/
def graph (U : Space → H ≃ₗᵢ[ℂ] H) (D : Submodule ℂ H) (b : Space) : Submodule ℝ (H × H) where
  carrier := {p | p.1 ∈ D ∧ Gen U b p.1 p.2}
  zero_mem' := by
    refine ⟨D.zero_mem, ?_⟩
    change HasDerivAt (fun t : ℝ => U (t • b) (0 : H)) 0 0
    simp only [map_zero]
    exact hasDerivAt_const _ _
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨D.add_mem hp hq, ?_⟩
    change HasDerivAt (fun t : ℝ => U (t • b) (p.1 + q.1)) (p.2 + q.2) 0
    simp only [map_add]
    exact HasDerivAt.add hp' hq'
  smul_mem' := by
    rintro r p ⟨hp, hp'⟩
    refine ⟨?_, ?_⟩
    · have e : (r • p).1 = (r : ℂ) • p.1 := (Complex.coe_smul r p.1).symm
      rw [e]
      exact D.smul_mem _ hp
    · have k := HasDerivAt.const_smul r hp'
      refine HasDerivAt.congr_of_eventuallyEq k (.of_forall fun t => ?_)
      exact ((tr U (t • b)).restrictScalars ℝ).map_smul r p.1

/-- The averaged positivity on the domain. -/
theorem average_nonneg (h : Rep U) (D : Submodule ℂ H) (hinv : ∀ a, ∀ ψ ∈ D, U a ψ ∈ D) (b : Space)
    (hpos : ∀ φ ∈ D, ∀ x, Gen U b φ x → 0 ≤ (⟪φ, -I • x⟫_ℂ).re) {ψ x : H} (hψ : ψ ∈ D) (hx : Gen U b ψ x) (s : ℝ) :
    0 ≤ (⟪∫ t in (0:ℝ)..s, U (t • b) ψ, -I • (U (s • b) ψ - ψ)⟫_ℂ).re := by
  let K := (graph U D b).topologicalClosure
  have hK : ∀ p ∈ K, 0 ≤ (⟪p.1, -I • p.2⟫_ℂ).re := by
    have hc : IsClosed {p : H × H | 0 ≤ (⟪p.1, -I • p.2⟫_ℂ).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_fst.inner (continuous_snd.const_smul (-I))))
    have hs : closure (graph U D b : Set (H × H)) ⊆ {p : H × H | 0 ≤ (⟪p.1, -I • p.2⟫_ℂ).re} :=
      closure_minimal (fun p hp => hpos p.1 hp.1 p.2 hp.2) hc
    exact fun p hp => hs hp
  have c : ∀ φ : H, Continuous fun t : ℝ => U (t • b) φ := fun φ => (h.cont φ).comp (continuous_line b)
  let P : ℝ → K := fun t => ⟨(U (t • b) ψ, U (t • b) x),
    Submodule.le_topologicalClosure _ ⟨hinv _ ψ hψ, hx.translate h t⟩⟩
  have hP : Continuous P := Continuous.subtype_mk ((c ψ).prodMk (c x)) _
  have hi : IntervalIntegrable P volume 0 s := hP.intervalIntegrable _ _
  have e1 : ∫ t in (0:ℝ)..s, U (t • b) ψ = ((∫ t in (0:ℝ)..s, P t : K) : H × H).1 :=
    ((ContinuousLinearMap.fst ℝ H H).comp K.subtypeL).intervalIntegral_comp_comm hi
  have e2 : ∫ t in (0:ℝ)..s, U (t • b) x = ((∫ t in (0:ℝ)..s, P t : K) : H × H).2 :=
    ((ContinuousLinearMap.snd ℝ H H).comp K.subtypeL).intervalIntegral_comp_comm hi
  have e3 : ∫ t in (0:ℝ)..s, U (t • b) x = U (s • b) ψ - ψ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hx.flow h t) ((c x).intervalIntegrable _ _), zero_smul, h.zero_apply]
  rw [← e3, e1, e2]
  exact hK _ (∫ t in (0:ℝ)..s, P t : K).2

theorem integrable_one (s : ℝ) : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Set.Ioc 0 s)) := integrable_const _

/-- The operator `∫₀ˢ U(t b) dt`. -/
def avg (h : Rep U) (b : Space) (s : ℝ) : H →L[ℂ] H := op h (integrable_one s) (continuous_line b)

theorem avg_apply (h : Rep U) (b : Space) {s : ℝ} (hs : 0 ≤ s) (ψ : H) : avg h b s ψ = ∫ t in (0:ℝ)..s, U (t • b) ψ := by
  rw [avg, op_apply, intervalIntegral.integral_of_le hs]
  simp only [one_smul]

/-- The averaged positivity for every vector. -/
theorem avg_nonneg (h : Rep U) (D : Submodule ℂ H) (hD : Dense (D : Set H)) (hinv : ∀ a, ∀ ψ ∈ D, U a ψ ∈ D) (b : Space)
    (hpos : ∀ φ ∈ D, ∀ x, Gen U b φ x → 0 ≤ (⟪φ, -I • x⟫_ℂ).re) (hex : ∀ ψ ∈ D, ∃ x, Gen U b ψ x) {s : ℝ} (hs : 0 ≤ s) (ψ : H) :
    0 ≤ (⟪avg h b s ψ, -I • (U (s • b) ψ - ψ)⟫_ℂ).re := by
  have hc : IsClosed {φ : H | 0 ≤ (⟪avg h b s φ, -I • (U (s • b) φ - φ)⟫_ℂ).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp
      ((avg h b s).continuous.inner (((U (s • b)).continuous.sub continuous_id).const_smul (-I))))
  refine closure_minimal (fun φ hφ => ?_) hc (hD ψ)
  obtain ⟨x, hx⟩ := hex φ hφ
  change 0 ≤ (⟪avg h b s φ, -I • (U (s • b) φ - φ)⟫_ℂ).re
  rw [avg_apply h b hs]
  exact average_nonneg h D hinv b hpos hφ hx s

end
end TargetReconstruction.Cone
