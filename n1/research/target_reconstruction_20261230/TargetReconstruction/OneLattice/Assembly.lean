import TargetReconstruction.OneLattice.Nodes
import TargetReconstruction.OneLattice.AssemblyB

namespace TargetReconstruction.OneLattice
open MeasureTheory Filter Paper Assembly
open scoped Topology SchwartzMap
noncomputable section

namespace Assembly

variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ}

/-- Sum the two limits over a partition on the support of the test. -/
theorem assemble (lim : LimitNode) (part : PartitionNode) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (A : ℕ → ℕ → Joint k →L[ℂ] ℂ) (C : ℕ → Word V → ℂ) (G : Points V) (v : Fin k → V)
    (hA : ∀ m, 0 < p m → ∀ g P, (⇑(P : Joint k) = weight g) → Separate (p m) (word v g) →
      (∀ i, ∀ x ∈ tsupport (g i), ∀ μ, |x μ| < p m / 2) →
      Tendsto (fun n => A m n P) atTop (𝓝 (C m (word v g))))
    (hC : ∀ w, Decreasing w → Tendsto (fun m => C m w) atTop (𝓝 (value G w)))
    (hG : ContinuousOn (fun x => G k x v) {x | Function.Injective x}) (f : Joint k) (hf : TimeOrdered f) :
    (∀ᶠ m in atTop, Tendsto (fun n => A m n f) atTop (𝓝 (limUnder atTop fun n => A m n f))) ∧
    Tendsto (fun m => limUnder atTop fun n => A m n f) atTop (𝓝 (∫ x, f x * G k x v)) := by
  obtain ⟨r, χ, hc, ht, hu⟩ := part k (tsupport f) hf.1 hf.2
  have hd (i : Fin r) : Decreasing (word v (χ i)) := by
    refine ⟨?_, List.pairwise_ofFn.mpr fun {_ _} h => ht i _ _ h⟩
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact hc i j
  have hi (i : Fin r) := integrableWeight (hc i) (hd i) hG
  have pieces (i : Fin r) := twoLimits lim (fun m n => (A m n).comp (localize (χ i)))
    (fun m g => C m (word v (factors (χ i) g))) (integralForm (hi i))
    ((longPeriods hp (hd i)).mono fun m hm g P hP =>
      hA m hm.1 _ _ (localize_product (hc i) hP) (hm.2 g).1 (hm.2 g).2)
    (fun g P hP => by
      rw [← value_product G (hi i) hP]
      exact hC _ (decreasing (hd i) g))
  choose T hT hI using pieces
  have split (x : Fin k → Space) : (∑ i, weight (χ i) x) * f x = f x := by
    by_cases hx : x ∈ tsupport f
    · exact (congrArg (· * f x) (hu x hx)).trans (one_mul _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have sum : ∑ i, localize (χ i) f = f := by
    ext x
    rw [sum_apply]
    simpa only [localize_apply (hc _), ← Finset.sum_mul] using split x
  have cut : ∀ᶠ m in atTop, Tendsto (fun n => A m n f) atTop (𝓝 (∑ i, T i m f)) := by
    filter_upwards [eventually_all.mpr hT] with m hm
    apply (tendsto_finsetSum Finset.univ (fun i _ => hm i f)).congr'
    exact .of_forall fun n => by simp only [ContinuousLinearMap.comp_apply, ← map_sum, sum]
  have int : (∑ i, integralForm (hi i) f) = ∫ x, f x * G k x v := by
    change (∑ i, ∫ x, weight (χ i) x * G k x v * f x) = _
    rw [← integral_finsetSum _ (fun i _ => integrableTest (hi i) f)]
    exact integral_congr_ae (.of_forall fun x => by
      dsimp only
      rw [← Finset.sum_mul, ← Finset.sum_mul, mul_right_comm, split])
  refine ⟨cut.mono fun _ h => tendsto_nhds_limUnder ⟨_, h⟩, ?_⟩
  rw [← int]
  exact (tendsto_finsetSum Finset.univ (fun i _ => hI i f)).congr'
    (cut.mono fun _ h => h.limUnder_eq.symm)

end Assembly

/-- Assemble time-ordered correlations from the two limits of words. -/
theorem assemblyNode : AssemblyNode := by
  intro lim part boxWords V _ _ o j c p N β Z F C G hc hp ht hcut hper hG
  let A (k : ℕ) (l : Fin k → Field) (m n : ℕ) :=
    latticeForm (N m n) (p m / N m n) (β m n) c (Z m n) l
  refine ⟨fun m k l f => limUnder atTop fun n => A k l m n f, ?_⟩
  simp only [← forall_and]
  intro k l f hf
  let v := fun i => timed j (unit (l i))
  have h := assemble lim part hp (A k l) C G v (by
    intro m hm g P hP hs hb
    apply (hcut m _ hs).congr'
    refine .of_forall fun n => ?_
    change (F m n).value (p m) (β m n) c (word v g) =
      latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l P
    rw [hP]
    exact boxWords V o (timed j) _ _ _ _ _ _ hm hc (ht m n) l g hb) hper (hG k v) f hf
  refine ⟨h.1, ?_⟩
  simpa only [v, timed_value, mul_assoc] using h.2

end
end TargetReconstruction.OneLattice
