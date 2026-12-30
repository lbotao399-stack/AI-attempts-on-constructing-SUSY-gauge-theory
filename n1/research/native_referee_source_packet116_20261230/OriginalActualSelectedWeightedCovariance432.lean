import OriginalActualHeldLocalTracePrice432
import Mathlib.Tactic
/-! Actual (10.20) root-weighted rows descend to the literal fixed
selected marginal C[I,I], and principal compression never adds
a Gaussian coordinate. Original (12.1) root radius is explicit. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualSelectedWeightedCovariance432
open OriginalActualHeldScorePrice432 OriginalActualHeldLocalTracePrice432
variable {ι κ:Type*} [Fintype ι] [Fintype κ]

theorem selected_sum_le (e:κ↪ι) (f:ι→ℝ) (hf:∀ i,0≤f i):
    (∑ j:κ,f (e j))≤∑ j:ι,f j:=by
  classical
  calc
    _ = ∑ j∈Finset.univ.image e,f j:=by
      rw [Finset.sum_image]
      exact e.injective.injOn
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hf i)

theorem actual_selected_weighted_rc (C:Matrix ι ι ℝ) (e:κ↪ι)
    (w:ι→ℝ) (K W:ℝ) (hK:0≤K) (hW:0≤W)
    (hr:∀ i,∑ j,|C i j|≤K*w i) (hc:∀ j,∑ i,|C i j|≤K*w j)
    (hsel:∀ i,w (e i)≤W):
    RC (C.submatrix e e) (K*W):=by
  refine ⟨mul_nonneg hK hW,?_,?_⟩
  · intro i
    exact (selected_sum_le e (fun j=>|C (e i) j|) (fun _=>abs_nonneg _)).trans
      ((hr (e i)).trans (mul_le_mul_of_nonneg_left (hsel i) hK))
  · intro j
    exact (selected_sum_le e (fun i=>|C i (e j)|) (fun _=>abs_nonneg _)).trans
      ((hc (e j)).trans (mul_le_mul_of_nonneg_left (hsel j) hK))

theorem actual_selected_root_radius_rc (C:Matrix ι ι ℝ) (e:κ↪ι)
    (d:ι→ℝ) (K R:ℝ) (p k:ℕ)
    (hK:0≤K) (hR:0≤R) (hd:∀ i,0≤d i)
    (hr:∀ i,∑ j,|C i j|≤K*(1+d i)^(p*k))
    (hc:∀ j,∑ i,|C i j|≤K*(1+d j)^(p*k))
    (hsel:∀ i,d (e i)≤R):
    RC (C.submatrix e e) (K*(1+R)^(p*k)):=by
  apply actual_selected_weighted_rc C e (fun i=>(1+d i)^(p*k)) K _ hK (by positivity) hr hc
  intro i
  exact pow_le_pow_left₀ (by linarith [hd (e i)]) (by linarith [hsel i]) _

theorem actual_selected_entryMass_le (C:Matrix ι ι ℝ) (e:κ↪ι):
    entryMass (C.submatrix e e)≤entryMass C:=by
  unfold entryMass
  calc
    _≤∑ i:κ,∑ j:ι,|C (e i) j|:=by
      apply Finset.sum_le_sum
      intro i _
      exact selected_sum_le e (fun j=>|C (e i) j|) (fun _=>abs_nonneg _)
    _≤_:=selected_sum_le e (fun i=>∑ j:ι,|C i j|)
      (fun _=>Finset.sum_nonneg fun _ _=>abs_nonneg _)

theorem actual_selected_inverse_entry_rc (Q:Matrix κ κ ℝ) (K:ℝ) (hK:0≤K)
    (h:∀ i j,|Q i j|≤K):RC Q ((Fintype.card κ:ℝ)*K):=by
  refine ⟨by positivity,?_,?_⟩
  · intro i
    calc
      _≤∑ _j:κ,K:=Finset.sum_le_sum (fun j _=>h i j)
      _=_:=by simp
  · intro j
    calc
      _≤∑ _i:κ,K:=Finset.sum_le_sum (fun i _=>h i j)
      _=_:=by simp

end XuGap.OriginalActualSelectedWeightedCovariance432
#print axioms XuGap.OriginalActualSelectedWeightedCovariance432.selected_sum_le
#print axioms XuGap.OriginalActualSelectedWeightedCovariance432.actual_selected_weighted_rc
#print axioms XuGap.OriginalActualSelectedWeightedCovariance432.actual_selected_root_radius_rc
#print axioms XuGap.OriginalActualSelectedWeightedCovariance432.actual_selected_entryMass_le
#print axioms XuGap.OriginalActualSelectedWeightedCovariance432.actual_selected_inverse_entry_rc
