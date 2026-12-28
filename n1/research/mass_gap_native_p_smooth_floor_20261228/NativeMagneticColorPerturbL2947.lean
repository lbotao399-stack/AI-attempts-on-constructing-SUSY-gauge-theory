import XuGap.NativeMagneticColorL2947
import XuGap.NativeMagneticPerturbBound947
namespace XuGap.NativeMagneticColorPerturbL2947
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix
open XuGap.MagneticSpin947 XuGap.MagneticLandauNormIdentity947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticGroundCover947 XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947
open XuGap.NativeMagneticColorL2947 XuGap.NativeMagneticNeutralLift947 XuGap.NativeMagneticPerturbBound947

abbrev mu := magMeasure.prod magMeasure

def rowOf (f:HaarRect→Spin) (hf:MemLp f 2 mu):RowL2:=hf.toLp f

def colorsOf (p n z:HaarRect→Spin) (hp:MemLp p 2 mu) (hn:MemLp n 2 mu) (hz:MemLp z 2 mu):ColorL2 :=
  colorRow (rowOf p hp) (rowOf n hn) (rowOf z hz)

theorem colorsOf_norm_sq (p n z:HaarRect→Spin) (hp:MemLp p 2 mu) (hn:MemLp n 2 mu) (hz:MemLp z 2 mu):
    ‖colorsOf p n z hp hn hz‖^2=∫ x,colorMass (p x) (n x) (z x)∂mu:=by
  unfold colorsOf rowOf
  rw [colorRow_norm_sq,rowL2_norm_sq,rowL2_norm_sq,rowL2_norm_sq]
  unfold colorMass
  have hP:=hp.integrable_norm_pow (by norm_num)
  have hN:=hn.integrable_norm_pow (by norm_num)
  have hZ:=hz.integrable_norm_pow (by norm_num)
  have h1 := integral_add (hP.add hN) (hZ.const_mul 2)
  have h2 := integral_add hP hN
  simp only [Pi.add_apply] at h1
  rw [h2,integral_const_mul] at h1
  exact h1.symm

/-- Physical L² perturbation bound with the true raw colour
trace normalization, on actual square-integrable rows. -/
theorem perturbation_L2_bound (phi:HaarRect→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ x,‖phi x‖≤C)
    (p n z:HaarRect→Spin) (hp:MemLp p 2 mu) (hn:MemLp n 2 mu) (hz:MemLp z 2 mu)
    (hp':MemLp (fun x=>chargedVariationPlus (phi x) (z x)) 2 mu)
    (hn':MemLp (fun x=>chargedVariationMinus (phi x) (z x)) 2 mu)
    (hz':MemLp (fun x=>neutralVariation (phi x) (p x) (n x)) 2 mu) :
    ‖colorsOf _ _ _ hp' hn' hz'‖≤2*C*‖colorsOf _ _ _ hp hn hz‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,colorsOf_norm_sq,colorsOf_norm_sq]
  let f (x:HaarRect):ℝ:=colorMass (p x) (n x) (z x)
  let g (x:HaarRect):ℝ:=colorMass (chargedVariationPlus (phi x) (z x)) (chargedVariationMinus (phi x) (z x))
    (neutralVariation (phi x) (p x) (n x))
  have hi : Integrable f mu := ((hp.integrable_norm_pow (by norm_num)).add
      (hn.integrable_norm_pow (by norm_num))).add ((hz.integrable_norm_pow (by norm_num)).const_mul 2)
  have hi' : Integrable g mu := ((hp'.integrable_norm_pow (by norm_num)).add
      (hn'.integrable_norm_pow (by norm_num))).add ((hz'.integrable_norm_pow (by norm_num)).const_mul 2)
  have hpt (x:HaarRect):g x≤4*C^2*f x:=by
    apply (perturbation_color_bound (phi x) (p x) (n x) (z x)).trans
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    unfold f colorMass
    gcongr
  have hh := integral_mono hi' (hi.const_mul (4*C^2)) hpt
  rw [integral_const_mul] at hh
  norm_num
  exact hh

def phiHaar (x:HaarRect):ℂ:=positiveSpinRow 1 2 (by norm_num) (by norm_num) (0,0) x 0

theorem phiHaar_positive (x:HaarRect):
    positiveSpinRow 1 2 (by norm_num) (by norm_num) (0,0) x=spin0Embed (phiHaar x):=by
  unfold phiHaar positiveSpinRow
  rfl

theorem phiHaar_negative (x:HaarRect):
    negativeSpinRow 1 2 (by norm_num) (by norm_num) (0,0) x=spinJ (spin0Embed (phiHaar x)):=by
  unfold negativeSpinRow
  rw [phiHaar_positive]

theorem phiHaar_norm_one :
    (∫ x,star (phiHaar x)*phiHaar x∂mu)=1:=by
  have h:⟪groundPlusL2,groundPlusL2⟫_ℂ=1:=by
    rw [inner_self_eq_norm_sq_to_K,groundPlusL2_norm]; norm_num
  rw [L2.inner_def] at h
  have hh : (∫ x,⟪groundPlusL2 x,groundPlusL2 x⟫_ℂ∂mu)=
      ∫ x,⟪positiveSpinRow 1 2 (by norm_num) (by norm_num) (0,0) x,
        positiveSpinRow 1 2 (by norm_num) (by norm_num) (0,0) x⟫_ℂ∂mu := by
    apply integral_congr_ae
    filter_upwards [(positiveSpinRow_memLp 1 2 (by norm_num) (by norm_num) (0,0)).coeFn_toLp] with x hx
    exact congrArg₂ (fun a b:Spin=>⟪a,b⟫_ℂ) hx hx
  rw [hh] at h
  simp_rw [phiHaar_positive] at h
  simpa [PiLp.inner_apply,spin0Embed,Fin.sum_univ_four,RCLike.inner_apply',mul_comm] using h

theorem readerPlus_integral (f:HaarRect→Spin) (hf:MemLp f 2 mu):
    ⟪groundPlusL2,rowOf f hf⟫_ℂ=∫ x,⟪spin0Embed (phiHaar x),f x⟫_ℂ∂mu:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(positiveSpinRow_memLp 1 2 (by norm_num) (by norm_num) (0,0)).coeFn_toLp,hf.coeFn_toLp] with x hx hy
  change ⟪groundPlusL2 x,(hf.toLp f) x⟫_ℂ=_
  change groundPlusL2 x = _ at hx
  rw [hx,hy,phiHaar_positive]

theorem readerMinus_integral (f:HaarRect→Spin) (hf:MemLp f 2 mu):
    ⟪groundMinusL2,rowOf f hf⟫_ℂ=∫ x,⟪spinJ (spin0Embed (phiHaar x)),f x⟫_ℂ∂mu:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(negativeSpinRow_memLp 1 2 (by norm_num) (by norm_num) (0,0)).coeFn_toLp,hf.coeFn_toLp] with x hx hy
  change ⟪groundMinusL2 x,(hf.toLp f) x⟫_ℂ=_
  change groundMinusL2 x = _ at hx
  rw [hx,hy,phiHaar_negative]

theorem read_low_perturb (a b:ℂ)
    (hp:MemLp (fun x=>perturbPlus (phiHaar x) a b) 2 mu)
    (hn:MemLp (fun x=>perturbMinus (phiHaar x) a b) 2 mu):
    actualReadCLM (colorRow (rowOf _ hp) (rowOf _ hn) 0)= !₂[2*Complex.I*b,2*Complex.I*a]:=by
  rw [actualReadCLM_apply]
  apply PiLp.ext
  intro i
  fin_cases i
  · change ⟪groundPlusL2,rowOf _ hp⟫_ℂ=_
    rw [readerPlus_integral]
    simp_rw [perturbPlus_read]
    rw [integral_const_mul,phiHaar_norm_one,mul_one]
    rfl
  · change ⟪groundMinusL2,rowOf _ hn⟫_ℂ=_
    rw [readerMinus_integral]
    simp_rw [perturbMinus_read]
    rw [integral_const_mul,phiHaar_norm_one,mul_one]
    rfl

end
end XuGap.NativeMagneticColorPerturbL2947
#print axioms XuGap.NativeMagneticColorPerturbL2947.colorsOf_norm_sq
#print axioms XuGap.NativeMagneticColorPerturbL2947.perturbation_L2_bound
#print axioms XuGap.NativeMagneticColorPerturbL2947.phiHaar_positive
#print axioms XuGap.NativeMagneticColorPerturbL2947.phiHaar_negative
#print axioms XuGap.NativeMagneticColorPerturbL2947.phiHaar_norm_one
#print axioms XuGap.NativeMagneticColorPerturbL2947.readerPlus_integral
#print axioms XuGap.NativeMagneticColorPerturbL2947.readerMinus_integral
#print axioms XuGap.NativeMagneticColorPerturbL2947.read_low_perturb
