import LocalBounds.Transport

/-!
# Change of variables with two energy constraints

The two constraints are essential for noncompact boosts. First truncate
both the argument and the inverse image. A countable increasing limit
then gives the transport identity on the entire orbit, with no local
finiteness or invariant density assumption on the scalar measure.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 700000

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {k : Z → Four} {t u : Z → Z}

theorem Compose.two_cut_map (hk : Measurable k) (ht : Measurable t) (hu : Measurable u)
    (inv : ∀ z, u (t z) = z) {α β : Measure Z}
    (finite : ∀ E : ℝ, 0 < E → ∀ K : Set Z, MeasurableSet K →
      (∀ z ∈ K, (k z).1 ≤ E) → (∀ z, t z ∈ K → (k z).1 ≤ E) → α (t ⁻¹' K) = β K) :
    α.map t = β := by
  apply Measure.ext
  intro K hK
  let A (n : ℕ) := {z : Z | z ∈ K ∧ (k z).1 ≤ (n:ℝ)+1 ∧ (k (u z)).1 ≤ (n:ℝ)+1}
  have ha (n : ℕ) : MeasurableSet (A n) :=
    hK.inter ((measurableSet_le hk.fst measurable_const).inter
      (measurableSet_le (hk.comp hu).fst measurable_const))
  have eq (n : ℕ) : (α.map t) (A n) = β (A n) := by
    rw [Measure.map_apply ht (ha n)]
    refine finite (n+1) (by positivity) _ (ha n) (fun z hz => hz.2.1) ?_
    intro z hz
    simpa only [inv] using hz.2.2
  have mono : Monotone A := by
    intro n m h z hz
    have h' : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
    exact ⟨hz.1,hz.2.1.trans h',hz.2.2.trans h'⟩
  have all : ⋃ n, A n = K := by
    apply Set.Subset.antisymm (iUnion_subset fun _ _ hz => hz.1)
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt (max (k z).1 (k (u z)).1)
    rw [max_lt_iff] at hn
    exact mem_iUnion.mpr ⟨n,hz,by linarith [hn.1],by linarith [hn.2]⟩
  rw [← all]
  exact tendsto_nhds_unique
    ((tendsto_measure_iUnion_atTop (μ := α.map t) mono).congr' (Eventually.of_forall eq))
    (tendsto_measure_iUnion_atTop (μ := β) mono)

def Compose.densityMeasure (μ : Measure Z) (f : Z → ℝ) : Measure Z :=
  μ.withDensity (fun z => ENNReal.ofReal (f z))

theorem Compose.weighted_transport (ht : Measurable t)
    {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g)
    (eq : (densityMeasure μ f).map t = densityMeasure μ g) :
    D2.Transport μ t f g := by
  intro w hw
  have h := lintegral_map hw ht (μ := densityMeasure μ f)
  rw [eq,densityMeasure,densityMeasure,lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal hw,
    lintegral_withDensity_eq_lintegral_mul (g := fun z => w (t z)) _ hf.ennreal_ofReal (hw.comp ht)] at h
  simp only [Pi.mul_apply,Function.comp_apply] at h
  simpa only [mul_comm] using h.symm

#print axioms XuGap.Compose.two_cut_map
#print axioms XuGap.Compose.weighted_transport
end XuGap
