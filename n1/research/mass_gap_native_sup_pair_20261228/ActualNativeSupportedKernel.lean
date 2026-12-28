import XuGap.ActualMagneticTransportedConvolution
namespace XuGap.ActualNativeSupportedKernel
noncomputable section
open scoped BigOperators
open XuGap.ActualMagneticTransportedConvolution
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L]
    [NormedRing A] [NormOneClass A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- A finite chart buffer and exact contractive outer transport. Long
paths need no delicate tail estimate: their length already pays the
same O(h * length) bound with fixed buffer constant. -/
theorem chart_path_bound (T:A) (len h σ c:ℝ) (hh:0<h) (hσ:0<σ) (_hc:0≤c)
    (_hlen:0≤len) (hT:‖T‖≤1)
    (hshort: h*len≤σ → ‖T-1‖≤c*h*len) :
    ‖T-1‖≤ (max c (2/σ))*h*len := by
  by_cases hs:h*len≤σ
  · exact (hshort hs).trans (by gcongr; exact le_max_left _ _)
  · have hb : ‖T-1‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have hd : 2≤(2/σ)*(h*len) := by
      apply (le_of_lt ?_)
      have hmul := mul_lt_mul_of_pos_left (lt_of_not_ge hs) (show 0<2/σ by positivity)
      simpa [div_mul_cancel₀ _ hσ.ne'] using hmul
    exact hb.trans (hd.trans (by rw [mul_assoc]; gcongr; exact le_max_right _ _))

/-- A comparison of the exact same lifted transported kernel and its
free constant transport, restricted to actual supported INPUT columns. -/
theorem supportedKernel_difference (shift:I→L→I)
    (hzero:∀ x,shift x 0=x) (hshift:∀ x r s,shift (shift x r) s=shift x (r+s))
    (T:I→L→A) (K:L→A) (hT:∀ x z,‖T x z‖≤1)
    (hK:Summable (fun z:L=>‖K z‖))
    (S:Finset I) (len:L→ℝ) (δ:ℝ) (hδ:0≤δ) (hlen:∀ r,0≤len r)
    (hL:Summable (fun r:L=>‖K r‖*len r))
    (hPath:∀ x r,shift x r∈S → ‖T x r-1‖≤δ*len r) :
    let D (x y:I) := if y∈S then transportedKernel shift T K x y-
      transportedKernel shift (fun _ _=>1) K x y else 0
    (∀ x,∑ y:I,‖D x y‖≤δ*∑' r:L,‖K r‖*len r) ∧
    (∀ y,∑ x:I,‖D x y‖≤δ*∑' r:L,‖K r‖*len r) := by
  let a (r:L) := δ*(‖K r‖*len r)
  have ha : Summable a := hL.mul_left _
  have ha0 (r:L) : 0≤a r := mul_nonneg hδ (mul_nonneg (norm_nonneg _) (hlen r))
  let D (x y:I) := if y∈S then transportedKernel shift T K x y-
      transportedKernel shift (fun _ _=>1) K x y else 0
  have hD (x y:I) : ‖D x y‖≤∑' r:L,if shift x r=y then a r else 0 := by
    have hsm : Summable (fun r:L=>if shift x r=y then a r else 0) :=
      Summable.of_nonneg_of_le (fun r=>by split <;> simp [ha0])
        (fun r=>by split <;> simp [ha0]) ha
    by_cases hy:y∈S
    · unfold D
      rw [if_pos hy]
      have h1 : Summable (fun r:L=>if shift x r=y then K r*T x r else (0:A)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
          (transportedKernel_term_norm shift T K hT x y) hK)
      have h2 : Summable (fun r:L=>if shift x r=y then K r*1 else (0:A)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
          (transportedKernel_term_norm shift (fun _ _=>1) K (fun _ _=>by simp) x y) hK)
      unfold transportedKernel
      rw [←h1.tsum_sub h2]
      have hbound (r:L) :
          ‖(if shift x r=y then K r*T x r else 0)-(if shift x r=y then K r*1 else 0)‖≤
            if shift x r=y then a r else 0 := by
        by_cases hr:shift x r=y
        · rw [if_pos hr,if_pos hr,if_pos hr,←mul_sub]
          have hp := hPath x r (by rwa [hr])
          exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (by unfold a; ring))
        · simp [hr]
      have hs := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hbound hsm
      exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hbound hsm)
    · simp only [D,if_neg hy,norm_zero]
      exact tsum_nonneg (fun r=>by split <;> simp [ha0])
  change (∀ x,∑ y:I,‖D x y‖≤_) ∧ (∀ y,∑ x:I,‖D x y‖≤_)
  constructor
  · intro x
    calc
      _ ≤ ∑ y:I,∑' r:L,if shift x r=y then a r else 0:=Finset.sum_le_sum fun y _=>hD x y
      _ = ∑' r:L,∑ y:I,if shift x r=y then a r else 0:=by
        symm
        exact Summable.tsum_finsetSum (fun y _=>Summable.of_nonneg_of_le
          (fun r=>by split <;> simp [ha0]) (fun r=>by split <;> simp [ha0]) ha)
      _ = _:=by simp_rw [Finset.sum_ite_eq,Finset.mem_univ,if_true]; unfold a; rw [tsum_mul_left]
  · intro y
    calc
      _ ≤ ∑ x:I,∑' r:L,if shift x r=y then a r else 0:=Finset.sum_le_sum fun x _=>hD x y
      _ = ∑' r:L,∑ x:I,if shift x r=y then a r else 0:=by
        symm
        exact Summable.tsum_finsetSum (fun x _=>Summable.of_nonneg_of_le
          (fun r=>by split <;> simp [ha0]) (fun r=>by split <;> simp [ha0]) ha)
      _ = _:=by
        have heq (r:L) : (∑ x:I,if shift x r=y then a r else 0)=a r := by
          have h (x:I) : (if shift x r=y then a r else 0)=(if shift y (-r)=x then a r else 0):=by
            have hh:=shift_inverse_iff shift hzero hshift x y r
            by_cases hx:shift x r=y
            · simp [hx,hh.mp hx]
            · have hneg : ¬shift y (-r)=x := fun hz=>hx (hh.mpr hz)
              simp [hx,hneg]
          simp_rw [h,Finset.sum_ite_eq,Finset.mem_univ,if_true]
        simp_rw [heq]
        unfold a; rw [tsum_mul_left]

#print axioms chart_path_bound
#print axioms supportedKernel_difference
end
end XuGap.ActualNativeSupportedKernel
