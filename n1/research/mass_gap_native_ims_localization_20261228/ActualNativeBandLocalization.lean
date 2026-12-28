import XuGap.ActualNativeLocalization
import XuGap.ActualNativeCommutator
import XuGap.ActualNativeGradientLocalization
import XuGap.ActualNativePatchComparison
namespace XuGap.ActualNativeBandLocalization
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeLocalization XuGap.ActualNativeCommutator XuGap.ActualNativeGradientLocalization XuGap.ActualNativePatchComparison
variable {I J D V:Type*} [Fintype I] [Fintype J] [Fintype D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local smooth gauge charts give a global native covariant-gradient
estimate from the actual flat band gradient floor. The supported
column error is the genuine chart-versus-flat kernel difference,
not an assumed global gauge close to identity. -/
theorem native_band_gradient_localized
    (K:I→I→V→L[ℝ]V) (U:D→I→V→L[ℝ]V) (s:D→I→I) (u:I→V)
    (χ:J→I→ℝ) (hχ:∀ x,∑ j,(χ j x)^2=1)
    (ds:I→I→ℝ) (hds:∀ x y,0≤ds x y)
    (Lχ MK eχ eK eU C₀:ℝ) (hl:0≤Lχ) (hm:0≤MK) (hχ0:0≤eχ)
    (hK0:0≤eK) (hU0:0≤eU) (hC0:0≤C₀)
    (hLip:∀ j x y,abs (χ j y-χ j x)≤Lχ*ds x y)
    (hrow:∀ x:I,∑ y:I,ds x y*‖K x y‖≤MK) (hcol:∀ y:I,∑ x:I,ds x y*‖K x y‖≤MK)
    (hU:∀ μ x,‖U μ x‖≤1) (hs:∀ μ,Function.Bijective (s μ))
    (hχd:∀ μ x,∑ j,(χ j (s μ x)-χ j x)^2≤eχ^2)
    (v:J→I→V) (A F R:J→I→I→V→L[ℝ]V) (W:J→D→I→V→L[ℝ]V)
    (hV:∀ j x,‖v j x‖=‖χ j x • u x‖)
    (hA:∀ j x,‖∑ y:I,A j x y (v j y)‖=‖∑ y:I,K x y (χ j y • u y)‖)
    (hW:∀ j μ x,‖W j μ x (v j (s μ x))-v j x‖=‖circGradient U s (fun y=>χ j y • u y) μ x‖)
    (hR:∀ j x y,R j x y (v j y)=F j x y (v j y)-A j x y (v j y))
    (hRr:∀ j x,∑ y,‖R j x y‖≤eK) (hRc:∀ j y,∑ x,‖R j x y‖≤eK)
    (hWe:∀ j μ x,‖W j μ x (v j (s μ x))-v j (s μ x)‖≤eU*‖v j (s μ x)‖)
    (hFlat:∀ j,∑ μ:D,∑ x:I,‖v j (s μ x)-v j x‖^2≤C₀*(∑ x:I,‖∑ y:I,F j x y (v j y)‖^2)) :
    (∑ μ:D,∑ x:I,‖circGradient U s u μ x‖^2)≤
      16*C₀*(∑ x:I,‖∑ y:I,K x y (u y)‖^2)+
      (16*C₀*(Fintype.card J:ℝ)*(Lχ*MK)^2+8*C₀*eK^2+4*(Fintype.card D:ℝ)*eU^2+
        2*(Fintype.card D:ℝ)*eχ^2)*(∑ x:I,‖u x‖^2) := by
  let g (j:J) := ∑ μ:D,∑ x:I,‖circGradient U s (fun y=>χ j y • u y) μ x‖^2
  let k (j:J) := ∑ x:I,‖∑ y:I,K x y (χ j y • u y)‖^2
  let n (j:J) := ∑ x:I,‖v j x‖^2
  let Dn : ℝ := Fintype.card D
  have hpatch (j:J) : g j≤4*C₀*k j+(4*C₀*eK^2+2*Dn*eU^2)*n j := by
    have h1 := supported_gradient_compare (W j) s (v j) eU hU0 hs (hWe j)
    simp_rw [hW j] at h1
    have h2 := supported_operator_compare (A j) (F j) (R j) (v j) eK hK0 (hR j) (hRr j) (hRc j)
    simp_rw [hA j] at h2
    change _≤2*k j+2*eK^2*n j at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hC0
    have h4 := (hFlat j).trans h3
    change g j≤_ at h1
    change g j≤_
    dsimp [Dn]
    nlinarith only [h1,h4]
  have hsums : ∑ j:J,g j≤4*C₀*(∑ j:J,k j)+(4*C₀*eK^2+2*Dn*eU^2)*(∑ j:J,n j) := by
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum] using
      (Finset.sum_le_sum (fun j _=>hpatch j) : (∑ j:J,g j) ≤ ∑ j:J,(4*C₀*k j+(4*C₀*eK^2+2*Dn*eU^2)*n j))
  have hn : ∑ j:J,n j=∑ x:I,‖u x‖^2 := by
    unfold n
    simp_rw [hV]
    exact partition_square χ hχ u
  rw [hn] at hsums
  let d := Real.sqrt (Fintype.card J:ℝ)*(Lχ*MK)
  have hd : d^2=(Fintype.card J:ℝ)*(Lχ*MK)^2 := by
    dsimp [d]; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hcomm := commutator_energy χ ds hds K u Lχ MK hl hm hLip hrow hcol
  rw [←hd] at hcomm
  have hloc := localization_energy χ hχ K u d (by dsimp [d]; positivity) hcomm
  change ∑ j:J,k j≤_ at hloc
  rw [hd] at hloc
  have hloc' := mul_le_mul_of_nonneg_left hloc (show 0≤4*C₀ by positivity)
  have hgl := gradient_localization χ hχ U s u hU eχ hχ0 hs hχd
  change _≤2*(∑ j:J,g j)+_ at hgl
  dsimp [Dn] at hsums
  nlinarith only [hsums,hloc',hgl]

#print axioms native_band_gradient_localized
end
end XuGap.ActualNativeBandLocalization
