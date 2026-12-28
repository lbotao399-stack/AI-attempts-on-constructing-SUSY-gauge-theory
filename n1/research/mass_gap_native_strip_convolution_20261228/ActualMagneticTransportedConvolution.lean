import XuGap.ActualMagneticGroupedDefect
namespace XuGap.ActualMagneticTransportedConvolution
noncomputable section
open scoped BigOperators

variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormOneClass A] [CompleteSpace A]

/-- Actual periodized lifted kernel with a given signed transport. -/
def transportedKernel (shift:I→L→I) (T:I→L→A) (K:L→A) (x y:I) : A :=
  ∑' z:L,if shift x z=y then K z*T x z else 0

omit [Fintype I] [AddCommGroup L] [DecidableEq L] [NormOneClass A] [CompleteSpace A] in
theorem transportedKernel_term_norm (shift:I→L→I) (T:I→L→A) (K:L→A)
    (hT:∀ x z,‖T x z‖≤1) (x y:I) (z:L) :
    ‖if shift x z=y then K z*T x z else 0‖≤‖K z‖ := by
  split
  · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hT x z) (norm_nonneg _)).trans_eq (mul_one _))
  · simp

omit [DecidableEq L] [NormOneClass A] in
/-- The actual product is the double sum over lifted displacements,
not over multiple independently selected periodic endpoints. -/
theorem transportedKernel_product (shift:I→L→I)
    (hshift:∀ x r s,shift (shift x r) s=shift x (r+s))
    (T:I→L→A) (K:L→A) (hT:∀ x z,‖T x z‖≤1)
    (hK:Summable (fun z:L=>‖K z‖))
    (hcomm:∀ x r s,Commute (T x r) (K s)) (x y:I) :
    (∑ v:I,transportedKernel shift T K x v*transportedKernel shift T K v y)=
      ∑' p:L×L,if shift x (p.1+p.2)=y then
        K p.1*K p.2*(T x p.1*T (shift x p.1) p.2) else 0 := by
  let f (u v:I) (z:L) := if shift u z=v then K z*T u z else 0
  have hf (u v:I) : Summable (fun z:L=>‖f u v z‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (transportedKernel_term_norm shift T K hT u v) hK
  have hpair (v:I) : Summable (fun p:L×L=>f x v p.1*f v y p.2) :=
    summable_mul_of_summable_norm (hf x v) (hf v y)
  have hprod (v:I) : transportedKernel shift T K x v*transportedKernel shift T K v y =
      ∑' p:L×L,f x v p.1*f v y p.2 := by
    change (∑' z,f x v z)*(∑' z,f v y z)=_
    exact (Summable.of_norm (hf x v)).tsum_mul_tsum (Summable.of_norm (hf v y)) (hpair v)
  simp_rw [hprod,←Summable.tsum_finsetSum (fun v _=>hpair v)]
  apply tsum_congr
  intro p
  rw [Finset.sum_eq_single (shift x p.1)]
  · unfold f
    rw [if_pos rfl,hshift]
    split_ifs
    · have hc:= (hcomm x p.1 p.2).eq
      calc
        _= K p.1*(T x p.1*K p.2)*T (shift x p.1) p.2 := by noncomm_ring
        _= _ := by rw [hc]; noncomm_ring
    · simp
  · intro v hv hne
    unfold f
    rw [if_neg (Ne.symm hne),zero_mul]
  · simp

def sumPair : L×L ≃ L×L where
  toFun p := (p.1+p.2,p.1)
  invFun p := (p.2,p.1-p.2)
  left_inv p := by rcases p with ⟨r,s⟩; simp [add_comm]
  right_inv p := by rcases p with ⟨r,s⟩; simp [add_comm]

omit [Fintype I] [NormOneClass A] in
/-- The free convolution identity is subtracted on the lift, before
periodization. The direct path reads just the combined displacement. -/
theorem transportedConvolution_free_cancel (shift:I→L→I) (hzero:∀ x,shift x 0=x)
    (T:I→L→A) (K:L→A) (hT:∀ x z,‖T x z‖≤1)
    (hT0:∀ x,T x 0=1) (hK:Summable (fun z:L=>‖K z‖))
    (hflat:∀ z, (∑' r:L,K r*K (z-r))=if z=0 then 1 else 0)
    (x y:I) :
    (∑' p:L×L,if shift x (p.1+p.2)=y then K p.1*K p.2*T x (p.1+p.2) else 0) =
      if x=y then 1 else 0 := by
  let f (p:L×L) := if shift x (p.1+p.2)=y then K p.1*K p.2*T x (p.1+p.2) else 0
  let g (p:L×L) := if shift x p.1=y then K p.2*K (p.1-p.2)*T x p.1 else 0
  have hfg : f=g ∘ sumPair := by
    funext p
    rcases p with ⟨r,s⟩
    simp [f,g,sumPair,add_comm]
  have hm : Summable (fun p:L×L=>‖K p.1‖*‖K p.2‖) := by
    have hn : Summable (fun z:L=>‖‖K z‖‖) := by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hK
    exact summable_mul_of_summable_norm (f:=fun z:L=>‖K z‖) (g:=fun z:L=>‖K z‖) hn hn
  have hN : Summable (fun p:L×L=>‖f p‖) := by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hm
    intro p
    unfold f
    split
    · exact (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (hT x _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    · simp
      positivity
  have hs : Summable f := Summable.of_norm hN
  rw [hfg] at hs
  have hg : Summable g := sumPair.summable_iff.mp hs
  have hinner (d:L) : (∑' r:L,g (d,r)) =
      if shift x d=y then (if d=0 then 1 else 0)*T x d else 0 := by
    by_cases h : shift x d=y
    · simp only [g,h,if_true]
      have hs' : Summable (fun r:L=>K r*K (d-r)) := by
        have hn : Summable (fun r:L=>‖K r*K (d-r)‖) := by
          have hb (r:L) : ‖K (d-r)‖≤∑' s:L,‖K s‖ := hK.le_tsum _ (fun _ _=>norm_nonneg _)
          apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hK.mul_right (∑' s:L,‖K s‖))
          intro r
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb r) (norm_nonneg _))
        exact Summable.of_norm hn
      rw [hs'.tsum_mul_right,hflat]
    · simp [g,h]
  change (∑' p,f p)=_
  rw [hfg]
  change (∑' p,g (sumPair p))=_
  rw [sumPair.tsum_eq,hg.tsum_prod]
  simp_rw [hinner]
  rw [tsum_eq_single 0]
  · simp [hzero,hT0]
  · intro d hd
    simp [hd]

omit [NormOneClass A] in
/-- The actual transported involution defect is a sum of local
path differences with the common free coefficients. The unit term
comes from exact lifted convolution, not a different reference. -/
theorem transportedKernel_defect_eq (shift:I→L→I)
    (hzero:∀ x,shift x 0=x) (hshift:∀ x r s,shift (shift x r) s=shift x (r+s))
    (T:I→L→A) (K:L→A) (hT:∀ x z,‖T x z‖≤1)
    (hT0:∀ x,T x 0=1) (hK:Summable (fun z:L=>‖K z‖))
    (hcomm:∀ x r s,Commute (T x r) (K s))
    (hflat:∀ z, (∑' r:L,K r*K (z-r))=if z=0 then 1 else 0)
    (x y:I) :
    (∑ v:I,transportedKernel shift T K x v*transportedKernel shift T K v y)-
      (if x=y then 1 else 0) =
      ∑' p:L×L,if shift x (p.1+p.2)=y then
        K p.1*K p.2*(T x p.1*T (shift x p.1) p.2-T x (p.1+p.2)) else 0 := by
  rw [transportedKernel_product shift hshift T K hT hK hcomm,
    ←transportedConvolution_free_cancel shift hzero T K hT hT0 hK hflat x y]
  let f (p:L×L) := if shift x (p.1+p.2)=y then K p.1*K p.2*(T x p.1*T (shift x p.1) p.2) else 0
  let g (p:L×L) := if shift x (p.1+p.2)=y then K p.1*K p.2*T x (p.1+p.2) else 0
  have hn : Summable (fun z:L=>‖‖K z‖‖) := by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hK
  have hm : Summable (fun p:L×L=>‖K p.1‖*‖K p.2‖) :=
    summable_mul_of_summable_norm (f:=fun z:L=>‖K z‖) (g:=fun z:L=>‖K z‖) hn hn
  have boundF (p:L×L) : ‖f p‖≤‖K p.1‖*‖K p.2‖ := by
    unfold f
    split
    · have ht : ‖T x p.1*T (shift x p.1) p.2‖ ≤ 1 :=
        (norm_mul_le _ _).trans ((mul_le_mul (hT x _) (hT _ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
      exact (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) ht (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    · simp
      positivity
  have boundG (p:L×L) : ‖g p‖≤‖K p.1‖*‖K p.2‖ := by
    unfold g
    split
    · exact (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (hT x _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    · simp
      positivity
  have hsF : Summable f := Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) boundF hm)
  have hsG : Summable g := Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) boundG hm)
  change (∑' p,f p)-(∑' p,g p)=_
  rw [←hsF.tsum_sub hsG]
  apply tsum_congr
  intro p
  unfold f g
  split_ifs <;> simp [mul_sub]

open XuGap.ActualMagneticGroupedDefect

omit [Fintype I] [DecidableEq I] [DecidableEq L] in
/-- The same physical shift action determines the incoming root of a
lifted displacement when the final endpoint is fixed. -/
theorem shift_inverse_iff (shift:I→L→I) (hzero:∀ x,shift x 0=x)
    (hshift:∀ x r s,shift (shift x r) s=shift x (r+s)) (x y:I) (d:L) :
    shift x d=y ↔ shift y (-d)=x := by
  constructor
  · intro h
    rw [←h,hshift,add_neg_cancel,hzero]
  · intro h
    rw [←h,hshift,neg_add_cancel,hzero]

omit [NormOneClass A] in
/-- Full square defect, both row and column, in the original lifted
convolution. A path has actual endpoint length and transport
discrepancy. No matrix-size factor occurs. -/
theorem transportedKernel_weighted_defect (shift:I→L→I)
    (hzero:∀ x,shift x 0=x) (hshift:∀ x r s,shift (shift x r) s=shift x (r+s))
    (T:I→L→A) (K:L→A) (hT:∀ x z,‖T x z‖≤1)
    (hT0:∀ x,T x 0=1) (hK:Summable (fun z:L=>‖K z‖))
    (hcomm:∀ x r s,Commute (T x r) (K s))
    (hflat:∀ z, (∑' r:L,K r*K (z-r))=if z=0 then 1 else 0)
    (w:I→I→ℝ) (hw:∀ x y,1≤w x y)
    (ell:L→ℝ) (a δ:ℝ) (hδ:0≤δ)
    (hdist:∀ x r s,w x (shift x (r+s))≤Real.exp (a*ell r)*Real.exp (a*ell s))
    (hpath:∀ x r s,‖T x r*T (shift x r) s-T x (r+s)‖≤δ*(ell r+ell s)^2)
    (h0:Summable (fun z:L=>Real.exp (a*ell z)*‖K z‖))
    (h2:Summable (fun z:L=>Real.exp (a*ell z)*‖K z‖*(ell z)^2)) :
    let S := transportedKernel shift T K
    let E (x y:I) := (∑ v:I,S x v*S v y)-(if x=y then 1 else 0)
    let M := 4*δ*(∑' z:L,Real.exp (a*ell z)*‖K z‖*(ell z)^2)*(∑' z:L,Real.exp (a*ell z)*‖K z‖)
    (∀ x,∑ y:I,w x y*‖E x y‖≤M) ∧
    (∀ y,∑ x:I,w x y*‖E x y‖≤M) := by
  let α (z:L) := Real.exp (a*ell z)*‖K z‖
  let D (x:I) (p:L×L) := K p.1*K p.2*(T x p.1*T (shift x p.1) p.2-T x (p.1+p.2))
  have ha (z:L) : 0≤α z := by unfold α; positivity
  have hb (x:I) (p:L×L) :
      w x (shift x (p.1+p.2))*‖D x p‖≤δ*α p.1*α p.2*(ell p.1+ell p.2)^2 := by
    have hD : ‖D x p‖≤(‖K p.1‖*‖K p.2‖)*(δ*(ell p.1+ell p.2)^2) :=
      (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (hpath x p.1 p.2) (norm_nonneg _) (by positivity))
    calc
      _≤(Real.exp (a*ell p.1)*Real.exp (a*ell p.2))*((‖K p.1‖*‖K p.2‖)*(δ*(ell p.1+ell p.2)^2)) :=
        mul_le_mul (hdist x p.1 p.2) hD (norm_nonneg _) (by positivity)
      _=_:=by unfold α; ring
  dsimp only
  constructor
  · intro x
    simp_rw [transportedKernel_defect_eq shift hzero hshift T K hT hT0 hK hcomm hflat]
    change (∑ y:I,w x y*‖∑' p:L×L,if shift x (p.1+p.2)=y then D x p else 0‖)≤_
    have h := infinite_grouped_second_moment (fun y=>w x y) (hw x)
      (fun p:L×L=>shift x (p.1+p.2)) (D x) α α ell ell δ ha ha hδ h0 h0 h2 h2 (hb x)
    refine h.trans_eq ?_
    unfold α
    ring
  · intro y
    simp_rw [transportedKernel_defect_eq shift hzero hshift T K hT hT0 hK hcomm hflat]
    let src (p:L×L) := shift y (-(p.1+p.2))
    have he (x:I) (p:L×L) :
        (if shift x (p.1+p.2)=y then D x p else 0) =
          (if src p=x then D (src p) p else 0) := by
      have hb := shift_inverse_iff shift hzero hshift x y (p.1+p.2)
      by_cases h:shift x (p.1+p.2)=y
      · have hh : src p=x := hb.mp h
        simp [h,hh]
      · have hh : ¬src p=x := fun hh=>h (hb.mpr hh)
        simp [h,hh]
    change (∑ x:I,w x y*‖∑' p:L×L,if shift x (p.1+p.2)=y then D x p else 0‖)≤_
    simp_rw [he]
    have hcol (p:L×L) : w (src p) y*‖D (src p) p‖≤δ*α p.1*α p.2*(ell p.1+ell p.2)^2 := by
      have hh : shift (src p) (p.1+p.2)=y :=
        (shift_inverse_iff shift hzero hshift (src p) y (p.1+p.2)).mpr rfl
      have h := hb (src p) p
      rwa [hh] at h
    have h := infinite_grouped_second_moment (fun x=>w x y) (fun x=>hw x y)
      src (fun p=>D (src p) p) α α ell ell δ ha ha hδ h0 h0 h2 h2 hcol
    refine h.trans_eq ?_
    unfold α
    ring

end
end XuGap.ActualMagneticTransportedConvolution

#print axioms XuGap.ActualMagneticTransportedConvolution.transportedKernel_term_norm
#print axioms XuGap.ActualMagneticTransportedConvolution.transportedKernel_product
#print axioms XuGap.ActualMagneticTransportedConvolution.transportedConvolution_free_cancel
#print axioms XuGap.ActualMagneticTransportedConvolution.transportedKernel_defect_eq
#print axioms XuGap.ActualMagneticTransportedConvolution.shift_inverse_iff
#print axioms XuGap.ActualMagneticTransportedConvolution.transportedKernel_weighted_defect
