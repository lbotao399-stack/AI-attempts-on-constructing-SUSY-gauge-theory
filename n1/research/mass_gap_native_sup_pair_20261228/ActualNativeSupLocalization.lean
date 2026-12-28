import XuGap.ActualNativeLocalization
import XuGap.ActualNativeCommutator
import XuGap.ActualNativePatchComparison
namespace XuGap.ActualNativeSupLocalization
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeLocalization XuGap.ActualNativeCommutator XuGap.ActualNativePatchComparison
variable {I J D V:Type*} [Fintype I] [Fintype J] [Fintype D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual square-partition sup bound using the flat native Sobolev
estimate on each genuine supported chart. No global physical H¹
embedding or coordinate-wise periodic magnetic trivialization. -/
theorem native_sup_localized
    (K:I→I→V→L[ℝ]V) (u:I→V)
    (χ:J→I→ℝ) (hχ:∀ x,∑ j,(χ j x)^2=1)
    (ds:I→I→ℝ) (hds:∀ x y,0≤ds x y)
    (Lχ : ℝ) (MK : ℝ) (eK C₀ Cmean Cgrad:ℝ) (hl:0≤Lχ) (hm:0≤MK)
    (hK0:0≤eK) (hC0:0≤C₀) (_hm0:0≤Cmean) (hg0:0≤Cgrad)
    (hLip:∀ j x y,abs (χ j y-χ j x)≤Lχ*ds x y)
    (hrow:∀ x:I,∑ y:I,ds x y*‖K x y‖≤MK) (hcol:∀ y:I,∑ x:I,ds x y*‖K x y‖≤MK)
    (v:J→I→V) (A F R:J→I→I→V→L[ℝ]V) (s:D→I→I)
    (hV:∀ j x,‖v j x‖=‖χ j x • u x‖)
    (hA:∀ j x,‖∑ y:I,A j x y (v j y)‖=‖∑ y:I,K x y (χ j y • u y)‖)
    (hR:∀ j x y,R j x y (v j y)=F j x y (v j y)-A j x y (v j y))
    (hRr:∀ j x,∑ y,‖R j x y‖≤eK) (hRc:∀ j y,∑ x,‖R j x y‖≤eK)
    (hFlat:∀ j,∑ μ:D,∑ x:I,‖v j (s μ x)-v j x‖^2≤C₀*(∑ x:I,‖∑ y:I,F j x y (v j y)‖^2))
    (hSob:∀ j x,‖v j x‖^2≤Cmean*(∑ y:I,‖v j y‖^2)+Cgrad*(∑ μ:D,∑ y:I,‖v j (s μ y)-v j y‖^2))
    (x:I) :
    ‖u x‖^2 ≤ 4*Cgrad*C₀*(∑ y:I,‖∑ z:I,K y z (u z)‖^2)+
      (Cmean+4*Cgrad*C₀*(Fintype.card J:ℝ)*(Lχ*MK)^2+
        2*Cgrad*C₀*eK^2)*(∑ y:I,‖u y‖^2) := by
  let k (j:J) := ∑ y:I,‖∑ z:I,K y z (χ j z • u z)‖^2
  let n (j:J) := ∑ y:I,‖v j y‖^2
  have hpatch (j:J) : ‖v j x‖^2≤2*Cgrad*C₀*k j+(Cmean+2*Cgrad*C₀*eK^2)*n j := by
    have h2 := supported_operator_compare (A j) (F j) (R j) (v j) eK hK0 (hR j) (hRr j) (hRc j)
    simp_rw [hA j] at h2
    change _≤2*k j+2*eK^2*n j at h2
    have h3 := (hFlat j).trans (mul_le_mul_of_nonneg_left h2 hC0)
    have h4 := mul_le_mul_of_nonneg_left h3 hg0
    have h5:=hSob j x
    change ‖v j x‖^2≤Cmean*n j+_ at h5
    linarith only [h4,h5]
  have hsums : (∑ j:J,‖v j x‖^2)≤2*Cgrad*C₀*(∑ j:J,k j)+(Cmean+2*Cgrad*C₀*eK^2)*(∑ j:J,n j) := by
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum] using
      (Finset.sum_le_sum (fun j _=>hpatch j) : (∑ j:J,‖v j x‖^2) ≤ ∑ j:J,(2*Cgrad*C₀*k j+(Cmean+2*Cgrad*C₀*eK^2)*n j))
  have hn : ∑ j:J,n j=∑ y:I,‖u y‖^2 := by
    unfold n
    simp_rw [hV]
    exact partition_square χ hχ u
  rw [hn] at hsums
  have hx : (∑ j:J,‖v j x‖^2)=‖u x‖^2 := by
    simp_rw [hV,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←Finset.sum_mul,hχ,one_mul]
  rw [hx] at hsums
  let d := Real.sqrt (Fintype.card J:ℝ)*(Lχ*MK)
  have hd : d^2=(Fintype.card J:ℝ)*(Lχ*MK)^2 := by dsimp [d]; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hcomm := commutator_energy χ ds hds K u Lχ MK hl hm hLip hrow hcol
  rw [←hd] at hcomm
  have hloc := localization_energy χ hχ K u d (by dsimp [d]; positivity) hcomm
  change ∑ j:J,k j≤_ at hloc
  rw [hd] at hloc
  have hloc' := mul_le_mul_of_nonneg_left hloc (show 0≤2*Cgrad*C₀ by positivity)
  linarith only [hsums,hloc']

#print axioms native_sup_localized
end
end XuGap.ActualNativeSupLocalization
