import XuGap.OriginalU05CommonCountableSubsequence851
import Mathlib.Topology.MetricSpace.Cauchy
open Set Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05DenseWordLimit851 {X I : Type*} [PseudoMetricSpace X]
    (b : I → X) (hDense : DenseRange b)
    (W : ℕ → X → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hLip : ∀ n x y, dist (W n x) (W n y) ≤ B*dist x y)
    (s : ℕ → ℕ) (w : I → ℂ)
    (h : ∀ i, Tendsto (fun n => W (s n) (b i)) atTop (𝓝 (w i))) :
    ∃ v : X → ℂ,
      (∀ x, Tendsto (fun n => W (s n) x) atTop (𝓝 (v x))) ∧
      (∀ i, v (b i) = w i) ∧
      ∀ x y, dist (v x) (v y) ≤ B*dist x y := by
  classical
  have hC (x : X) : CauchySeq (fun n => W (s n) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨i,hi⟩ := hDense.exists_dist_lt x (show 0 < ε/(4*(B+1)) by positivity)
    have hbxy : B*dist (b i) x < ε/4 := by
      have hB' : B+1>0 := by linarith
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4*(B+1))).1 hi
      rw [dist_comm x (b i)] at h1
      have h2 := mul_nonneg (show 0 ≤ dist (b i) x from dist_nonneg) (show 0 ≤ (1:ℝ) by norm_num)
      nlinarith
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h i).cauchySeq (ε/2) (half_pos hε)
    refine ⟨N,fun m hm n hn => ?_⟩
    have h₁ := hLip (s m) x (b i)
    have h₂ := hLip (s n) (b i) x
    rw [dist_comm x (b i)] at h₁
    have ht₁ := dist_triangle (W (s m) x) (W (s m) (b i)) (W (s n) x)
    have ht₂ := dist_triangle (W (s m) (b i)) (W (s n) (b i)) (W (s n) x)
    linarith [hN m hm n hn]
  choose v hv using fun x => cauchySeq_tendsto_of_complete (hC x)
  refine ⟨v,hv,fun i => tendsto_nhds_unique (hv (b i)) (h i),?_⟩
  intro x y
  exact le_of_tendsto (x := (atTop : Filter ℕ)) ((hv x).dist (hv y))
    (Eventually.of_forall fun n => hLip (s n) x y)
#print axioms originalU05DenseWordLimit851
end XuGap.NativeSchwartz
