import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Exact periodization of the absolutely summable ordered two-kernel
convolution over a finite additive quotient. It retains all alias
pairs rather than selecting a representative, and pays no volume
factor. A generic tool for actual periodic physical kernels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {A B:Type}[AddCommGroup A][AddCommGroup B][Fintype B][DecidableEq B]

def rawTopNativePeriodize432(φ:A→+B)(f:A→ℝ)(b:B):ℝ:=
  ∑'x:A,if φ x=b then f x else 0

theorem rawTopNativePeriodizeConvolution432(φ:A→+B)(f g:A→ℝ)
    (hf:Summable (fun x=>|f x|))(hg:Summable (fun x=>|g x|))(b:B):
    ∑y:B,rawTopNativePeriodize432 φ f y*rawTopNativePeriodize432 φ g (b-y)=
      ∑'p:A×A,if φ (p.1+p.2)=b then f p.1*g p.2 else 0:=by
  classical
  let F:=fun (y:B)(x:A)=>if φ x=y then f x else 0
  let G:=fun (y:B)(x:A)=>if φ x=y then g x else 0
  have hFn(y:B):Summable (fun x:A=>‖F y x‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hf
    intro x
    unfold F
    split <;> simp [Real.norm_eq_abs]
  have hGn(y:B):Summable (fun x:A=>‖G y x‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hg
    intro x
    unfold G
    split <;> simp [Real.norm_eq_abs]
  let H:=fun(y:B)(p:A×A)=>F y p.1*G (b-y) p.2
  have hH(y:B):Summable (H y):=summable_mul_of_summable_norm (hFn y) (hGn (b-y))
  have hprod(y:B):rawTopNativePeriodize432 φ f y*rawTopNativePeriodize432 φ g (b-y)=∑'p:A×A,H y p:=
    tsum_mul_tsum_of_summable_norm (hFn y) (hGn (b-y))
  simp_rw [hprod]
  rw [←Summable.tsum_finsetSum (fun y _=>hH y)]
  apply tsum_congr
  intro p
  rw [Finset.sum_eq_single (φ p.1)]
  · unfold H F G
    simp only [if_true,map_add]
    by_cases h:φ (p.1+p.2)=b
    · have he:φ p.2=b-φ p.1:=by
        rw [map_add] at h
        exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using h)
      simp [h,he]
    · have he:φ p.2≠b-φ p.1:=by
        intro he
        apply h
        rw [map_add,he]
        abel
      have hh:φ p.1+φ p.2≠b:=by simpa only [map_add] using h
      simp [hh,he]
  · intro y _ hy
    unfold H F
    simp [Ne.symm hy]
  · simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizeConvolution432
