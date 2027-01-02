import FieldMoving
import FieldFamily

/-! # Application to the averaged reflected Schwinger form

Each member may have a different rank, including rank zero. The only
remaining difference between the moving tensor and the exact reflected
Grassmann family is the signed field and plaquette defect proved in
FieldFamily. Its control and the finite sign estimate are independent
hypotheses in the final implication.
-/
namespace Paper.Reflection
open Filter MeasureTheory
open scoped SchwartzMap Topology ComplexOrder
noncomputable section
variable {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → Field) (f : ∀ i, 𝓢(Fin (k i) → Space,ℂ))

def schwingerFamily (T : QuantumTheory) : ℂ :=
  ∑ i, ∑ j, (∏ p, adjointFactor (m i p)) *
    T.schwinger (pairedLabels (m i) (m j)) (pairedTest 0 (f i) (f j))

def movingTensor {N : ℕ+} (a β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ) : ℂ :=
  ∑ i, ∑ j, (∏ p, adjointFactor (m i p)) *
    latticeCorrelation (N:=N) a β w Z (pairedLabels (m i) (m j)) (pairedTest a (f i) (f j))

def orientationDifference {N : ℕ+} (a β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ) : ℂ :=
  ∑ i, ∑ j, reflectedMatrixEntry a β w Z (m j) (f i) (f j)
    (fun x U => adjointProduct (opposite N) Z (siteWord x (m i)) U - tensorPartner Z x (m i) U)

variable (hf : ∀ i, TimeOrdered (f i))
    (hp : ∀ i, ∀ u ∈ tsupport (f i), ∀ j, 0 < u j 3)
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ) (Z : ℕ → Matrix Field Field ℂ)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    {S : Type} [MeasurableSpace S] (P : Measure S) (T : S → QuantumTheory)
    (h : ∀ {d : ℕ} (l : Fin d → Field) (φ : 𝓢(Fin d → Space,ℂ)), TimeOrdered φ →
      Integrable (fun s => (T s).schwinger l φ) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ)
        atTop (𝓝 (∫ s, (T s).schwinger l φ ∂P)))

include hf hp ha hz h in
theorem movingTensor_schwinger :
    Integrable (fun s => schwingerFamily m f (T s)) P ∧
    Tendsto (fun n => movingTensor (N:=N n) m f (a n) (β n) w (Z n)) atTop
      (𝓝 (∫ s, schwingerFamily m f (T s) ∂P)) := by
  have ht (i j : ι) := orderedPairTest_schwinger (hf i) (hf j) (hp i) (hp j)
    N a β w Z (pairedLabels (m i) (m j)) ha hz P T h
  have hi (i j : ι) : Integrable (fun s => (∏ p, adjointFactor (m i p)) *
      (T s).schwinger (pairedLabels (m i) (m j)) (pairedTest 0 (f i) (f j))) P :=
    (ht i j).1.const_mul _
  have hr (i : ι) := integrable_finsetSum Finset.univ fun j _ => hi i j
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hr i),?_⟩
  unfold schwingerFamily movingTensor
  rw [integral_finsetSum _ (fun i _ => hr i)]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine tendsto_finsetSum _ fun j _ => ?_
  rw [integral_const_mul]
  exact tendsto_const_nhds.mul (ht i j).2

variable (hw : IsCutoff w) (hN : ∀ᶠ n in atTop, Even (N n).val)
  (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop)
  (hZ : ∀ n u v, ¬ (u.fermionic ↔ v.fermionic) → Z n u v = 0)

include hf hp ha hz h hw hN hn hZ in
theorem pairedFamily_corrected_limit :
    Tendsto (fun n =>
      expectation (β n) w (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n)) -
      orientationDifference (N:=N n) m f (a n) (β n) w (Z n))
      atTop (𝓝 (∫ s, schwingerFamily m f (T s) ∂P)) := by
  refine (movingTensor_schwinger m f hf hp N a β w Z ha hz P T h).2.congr' ?_
  have ht := eventually_all.mpr fun i => positiveWindow_eventually (hf i) (hp i) N a ha hz hn
  filter_upwards [hN,ht] with n he hs
  have heq : expectation (β n) w (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n)) -
      movingTensor (N:=N n) m f (a n) (β n) w (Z n) =
      orientationDifference (N:=N n) m f (a n) (β n) w (Z n) :=
    expectation_pairedFamily_difference (Z n) (hZ n) (β n) hw m (fun i => ⇑(f i))
      (a n) (ha n) he hs
  rw [← heq,sub_sub_cancel]

include hf hp ha hz h hw hN hn hZ in
theorem pairedFamily_spatial_limit
    (he : ∀ᶠ n in atTop, ∀ i j p, star (Z n (m i j) p) * adjointFactor p =
      adjointFactor (m i j) * Z n (adjointLabel (m i j)) (adjointLabel p))
    (hs : ∀ᶠ n in atTop, ∀ i j p, Z n (m i j) p ≠ 0 → spatialLabel p) :
    Tendsto (fun n => expectation (β n) w
      (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n)))
      atTop (𝓝 (∫ s, schwingerFamily m f (T s) ∂P)) := by
  refine (movingTensor_schwinger m f hf hp N a β w Z ha hz P T h).2.congr' ?_
  have ht := eventually_all.mpr fun i => positiveWindow_eventually (hf i) (hp i) N a ha hz hn
  filter_upwards [hN,ht,he,hs] with n heven hwin heq hsp
  exact (expectation_pairedFamily_spatial (Z n) (hZ n) (β n) hw m (fun i => ⇑(f i))
    (a n) (ha n) heven hwin heq hsp).symm

theorem complex_nonneg_of_approx {u : ℕ → ℂ} {z : ℂ} (hu : Tendsto u atTop (𝓝 z))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ q : ℂ, 0 ≤ q ∧ ‖q - u n‖ < ε) :
    0 ≤ z := by
  have hcl : z ∈ closure (Set.Ici (0:ℂ)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn,q,hq,he⟩ := ((Metric.tendsto_nhds.mp hu (ε/2) (half_pos hε)).and
      (hs (ε/2) (half_pos hε))).exists
    rw [← dist_eq_norm] at he
    refine ⟨q,hq,?_⟩
    rw [dist_comm]
    exact (dist_triangle _ (u n) _).trans_lt ((add_lt_add he hn).trans_eq (add_halves _))
  rwa [isClosed_Ici.closure_eq,Set.mem_Ici] at hcl

include hf hp ha hz h hw hN hn hZ in
theorem schwingerFamily_nonneg
    (hd : Tendsto (fun n => orientationDifference (N:=N n) m f (a n) (β n) w (Z n))
        atTop (𝓝 0))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ q : ℂ, 0 ≤ q ∧
      ‖q - expectation (β n) w (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n))‖ < ε) :
    0 ≤ ∫ s, schwingerFamily m f (T s) ∂P := by
  have hc := pairedFamily_corrected_limit m f hf hp N a β w Z ha hz P T h hw hN hn hZ
  have hl := hc.add hd
  simp only [sub_add_cancel,add_zero] at hl
  exact complex_nonneg_of_approx hl hs


include hf hp ha hz h hw hN hn hZ in
theorem schwingerFamily_spatial_nonneg
    (he : ∀ᶠ n in atTop, ∀ i j p, star (Z n (m i j) p) * adjointFactor p =
      adjointFactor (m i j) * Z n (adjointLabel (m i j)) (adjointLabel p))
    (hs : ∀ᶠ n in atTop, ∀ i j p, Z n (m i j) p ≠ 0 → spatialLabel p)
    (hsign : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ q : ℂ, 0 ≤ q ∧
      ‖q - expectation (β n) w (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n))‖ < ε) :
    0 ≤ ∫ s, schwingerFamily m f (T s) ∂P :=
  complex_nonneg_of_approx (pairedFamily_spatial_limit m f hf hp N a β w Z ha hz P T h
    hw hN hn hZ he hs) hsign

end
end Paper.Reflection
