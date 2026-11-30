-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Uniform

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Branch YM.Lattice YM.Wilson
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius ContDiff BigOperators

attribute [local instance] Gauge.frobInner

/-- The weighted squared distances split into the variance and the centroid distance. -/
private theorem squared_distances {G : Gauge} {n : Type} [Fintype n]
    (w : n → ℝ) (hw : ∑ i, w i = 1) (f : n → G.El) (V : G.Mat) :
    ∑ i, w i * ‖G.mat (f i) - V‖^2 =
      (∑ i, w i * ‖G.mat (f i)‖^2) - ‖∑ i, w i • G.mat (f i)‖^2 +
      ‖(∑ i, w i • G.mat (f i)) - V‖^2 := by
  simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hw, sum_inner]
  simp only [real_inner_smul_left, Finset.mul_sum, one_mul]
  simp_rw [mul_left_comm (w _) 2]
  abel

/-- Either the trial point or a point in the original sample enters the source's
nearest-point tube when the cost is below twice its original sufficient cutoff. -/
theorem weighted_tube_from_cost (G : Gauge) (r : ℝ) (hr : 0 < r)
    (tube : ∀ X : G.Mat, ∀ v, ‖X - G.mat v‖ < r → ∃! u, G.Nearest u X)
    {n : Type} [Fintype n] (w : n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : n → G.El) (v : G.El) (hv : (∑ i, w i * G.price (f i * v⁻¹)) < r^2 / G.repDim) :
    ∃! u, G.Nearest u (∑ i, w i • G.mat (f i)) := by
  let m := ∑ i, w i • G.mat (f i)
  suffices h : ∃ u : G.El, ‖m - G.mat u‖ < r by
    obtain ⟨u, hu⟩ := h
    exact tube m u hu
  by_contra! h
  have hdist (u : G.El) : r^2 ≤ ‖m - G.mat u‖^2 :=
    (sq_le_sq₀ hr.le (norm_nonneg _)).2 (h u)
  have hvar : r^2 ≤ ∑ i, w i * ‖G.mat (f i) - m‖^2 := by
    calc
      r^2 = ∑ i, w i * r^2 := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by simpa only [norm_sub_rev (G.mat (f i)) m] using hdist (f i)) (hw i)
  have he : ∑ i, w i * ‖G.mat (f i) - G.mat v‖^2 =
      (∑ i, w i * ‖G.mat (f i) - m‖^2) + ‖m - G.mat v‖^2 := by
    rw [squared_distances w hs f (G.mat v), squared_distances w hs f m]
    simp [m]
  have hp : ∑ i, w i * ‖G.mat (f i) - G.mat v‖^2 =
      (G.repDim : ℝ) * 2 * ∑ i, w i * G.price (f i * v⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← price_diff]
    ring
  have hd : (0 : ℝ) < G.repDim := by exact_mod_cast G.dimPos
  have hcost := (lt_div_iff₀ hd).mp hv
  linarith [hdist v, hvar, he, hp]

theorem recovered_weighted_unique (G : Gauge) : ∃ δ : ℝ, 0 < δ ∧ ∀ (n : Type) [Fintype n],
    ∀ (w : n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → ∀ f : n → G.El,
    (∃ u : G.El, (∑ i, w i * G.price (f i * u⁻¹)) < δ) →
    ∃! u, G.Nearest u (∑ i, w i • G.mat (f i)) := by
  obtain ⟨r,hr,H⟩ := G.nearest_tube
  have hd : (0 : ℝ) < G.repDim := by exact_mod_cast G.dimPos
  exact ⟨r^2/G.repDim, div_pos (sq_pos_of_pos hr) hd, fun _ _ w hw hs f ⟨v,hv⟩ =>
    weighted_tube_from_cost G r hr H w hw hs f v hv⟩


/-- The synchronization estimate in the source takes a closed matrix ball. -/
theorem closed_frame_from_alignment (G : Gauge) : ∃ δ : ℝ, 0 < δ ∧ ∀ P : Patch,
    ∀ U : CoverConfig G,
    (∀ l k x y, G.chord (P.via (P.axial U (P.center,l)) U x y k) ≤ δ) →
    ∃! h, P.minimizing U h := by
  obtain ⟨d,hd,H⟩ := align G
  refine ⟨d/G.colorScale, div_pos hd G.colorScale_pos, fun P U ht => ?_⟩
  let a := P.axial U (P.center,1)
  let A : Pairs P.Points Lattice.Order G :=
    { W := P.via a U
      mirror := backOrder
      same := fun i k => by simp [Patch.via,travel]
      reflect := fun i j k => by
        unfold Patch.via; rw [back_route]
        have h : travel U j.val (reverse (route i.val j.val k)) = (travel U i.val (route i.val j.val k))⁻¹ := by
          convert (travel_reverse (route i.val j.val k) U i.val) using 1
          simp only [route_end]
        rw [h]; group }
  have hw (x y k) : ‖G.mat (A.W x y k) - 1‖ ≤ d := by
    have hh : G.chord (A.W x y k) ≤ d/G.colorScale := ht 1 k x y
    exact (div_le_div_iff_of_pos_right G.colorScale_pos).mp hh
  let toA (b : P.Frame G) : P.Frame G := fun x => b x*(a x)⁻¹
  have he (b) : P.score U b = A.cost (toA b) := by
    have hh (i j k) : A.term (toA b) i j k = G.price (P.via b U i j k) := by
      unfold Pairs.term toA
      simp only [A,Patch.via]; congr 1; group
    unfold Pairs.cost; simp_rw [hh]
    rfl
  have hs (b : P.Frame G) (h : P.minimizing U b) : A.Solves (toA b) := by
    intro f
    let p : P.Frame G := fun i => f i*a i
    let q : P.Frame G := fun i => (p P.center)⁻¹*p i
    have hx := h.2 q (by simp [q]); rw [he,he] at hx
    rw [show toA q = (fun i => (p P.center)⁻¹ * f i) by ext i; simp only [p,q,toA, mul_assoc, mul_inv_cancel,mul_one],A.moves] at hx
    exact hx
  obtain ⟨b,hb⟩ := P.min_exists U
  refine ⟨b,hb,fun f hf => ?_⟩
  obtain ⟨c,hc'⟩ := H _ _ A hw (toA b) (toA f) (hs _ hb) (hs _ hf)
  have hx := hc' P.center
  simp only [toA,hb.1,hf.1, one_mul,mul_eq_right] at hx
  funext i
  exact mul_right_cancel (by simpa only [hx,toA,one_mul] using (hc' i).symm)

theorem recovered_frame_unique (G : Gauge) : ∃ δ : ℝ, 0 < δ ∧ ∀ C : KernelChoices, C.frame_cut ≤ δ → ∀ P : Patch,
    ∀ U : CoverConfig G, P.usesMin C U → ∃! h, P.minimizing U h := by
  obtain ⟨δ, hδ, H⟩ := closed_frame_from_alignment G
  exact ⟨δ,hδ,fun _ hc P U h => H P U (fun l k x y => (h l k x y).le.trans hc)⟩

theorem recovered_predictor_unique (G : Gauge) : ∃ δ : ℝ, 0 < δ ∧ ∀ C : KernelChoices, C.predictor_cut ≤ δ → ∀ P : Patch,
    ∀ Y : P.Connector G, P.usesBest C Y → ∃! u, ∀ v, P.bondCost Y u ≤ P.bondCost Y v := by
  obtain ⟨δ,hn,H⟩ := recovered_weighted_unique G
  refine ⟨δ,hn,fun C hc P Y h => ?_⟩
  obtain ⟨u,hu,hy⟩ := H P.Points P.weight P.weight_nonneg P.weight_sum Y ⟨P.best Y, lt_of_lt_of_le h hc⟩
  exact ⟨u, (min_iff P.weight P.weight_sum Y u).1 hu, fun j hj => hy j ((min_iff _ P.weight_sum Y _).2 (show ∀ _, _ from hj))⟩


#print axioms weighted_tube_from_cost
#print axioms recovered_weighted_unique
#print axioms closed_frame_from_alignment
#print axioms recovered_frame_unique
#print axioms recovered_predictor_unique
end OctoberRecovery
