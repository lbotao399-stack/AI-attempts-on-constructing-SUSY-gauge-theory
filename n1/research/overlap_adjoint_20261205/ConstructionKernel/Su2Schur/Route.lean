import Su2Network.Physical

/-! Open walks also control the closed weight used for scalar analyticity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


/-- Shortest open walk with the two prescribed endpoints and the prescribed support. -/
def route (x y : Site n) (L : List (Label n)) : ℕ :=
  sInf {k : ℕ | ∃ w : List (Label n), (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w y = k}

theorem route_le (x y : Site n) (L : List (Label n)) : route x y L ≤ walk x L y :=
  Nat.sInf_le ⟨L,fun _ => Iff.rfl,rfl⟩

theorem route_realized (x y : Site n) (L : List (Label n)) :
    ∃ w : List (Label n), (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w y = route x y L :=
  Nat.sInf_mem (s:={k : ℕ | ∃ w : List (Label n), (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w y = k})
    ⟨_,L,fun _ => Iff.rfl,rfl⟩

theorem route_perm (x y : Site n) {k : ℕ} (v : Fin k → Label n) (σ : Equiv.Perm (Fin k)) :
    route x y (List.ofFn (v ∘ σ)) = route x y (List.ofFn v) := by
  unfold route
  simp_rw [support_perm v σ]

theorem route_lower [NeZero n] (x y : Site n) (L : List (Label n)) :
    Network.length x y ≤ route x y L ∧
    ∀ a ∈ L, Network.length a.1.1 x ≤ route x y L := by
  obtain ⟨w,hw,he⟩ := route_realized x y L
  rw [← he]
  refine ⟨endpoints _ _ _,fun a h => ?_⟩
  rw [Network.flip]
  exact to_mark x y ((hw a).mpr h)

theorem closed_cost [NeZero n] (d : Window) (x y : Site n) (L : List (Label n)) (z : ℂ) :
    ‖z‖ * toll d (encode L) ≤ Network.price d x y L z := by
  have hr := d.radius_pos
  have ht := d.rate_pos
  have hh : extent L ≤ walk x L y + Network.length x y := by
    have hg := join x y x L []
    rw [List.append_nil,walk,Network.flip y x] at hg
    exact (extent_le L x).trans hg
  have he : (extent L:ℝ) ≤ (walk x L y : ℝ) + Network.length x y := by exact_mod_cast hh
  have hp : (Network.length x y : ℝ) ≤ walk x L y := Nat.cast_le.mpr (endpoints x y L)
  rw [Network.price,toll,decode,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by simp only [encode]; positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

theorem open_expansion [NeZero n] {d : Window} {x y : Site n} {F : Chart n → ℂ} {b : ℝ}
    (h : Expands d x y F b) :
    ∃ E : Expansion d F b b, Summable (fun i => Network.price d x y (letters (E.index i)) (E.coeff i)) ∧
    (∑' i, Network.price d x y (letters (E.index i)) (E.coeff i)) ≤ b := by
  obtain ⟨I,w,a,hs,hb,he⟩ := h
  have hf := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (toll_pos d (encode (w i))).le)
    (fun i => closed_cost d x y (w i) (a i)) hs
  have hk := (hf.tsum_le_tsum (fun i => closed_cost d x y (w i) (a i)) hs).trans hb
  refine ⟨⟨I,fun i => encode (w i),a,hf,hk,?_,?_⟩,?_,?_⟩
  · intro t
    have hm (i : I) := mul_le_mul_of_nonneg_left (marked_le d t (encode (w i))) (norm_nonneg (a i))
    exact ((Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (marked_nonneg _ _ _))
      hm hf).tsum_le_tsum hm hf).trans hk
  · simpa only [decode] using he
  · simpa only [decode] using hs
  simpa only [decode] using hb

end XuGap.Su2Construction.Schur
end
