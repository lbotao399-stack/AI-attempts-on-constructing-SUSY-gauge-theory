import XuGap.ActualStationaryCountableMarkedProduct948

/-! Original Curvature (3) termwise comparison path length
includes BOTH concatenated paths AND the direct one. The true
triple-order labels have total d≤2(u+v) and defect ≤2δ(u+v)².
Pay the complete rooted length with the original Fourier moments
at twice the rate, not with just net displacement. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteCompareWeight948
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryCountableMarkedProduct948

theorem complete_compare_weight (a δ u v d c:ℝ)
    (ha:0≤a) (hδ:0≤δ) (hu:0≤u) (hv:0≤v) (hd:0≤d) (hc:0≤c)
    (hlen:d≤2*(u+v)) (hcap:c≤2*δ*(u+v)^2):
    rootedWeight a d*c≤
      8*δ*(rootedWeight (2*a) u*u^2*rootedWeight (2*a) v+
        rootedWeight (2*a) u*rootedWeight (2*a) v*v^2):=by
  have h1:=rootedWeight_mono a d (2*(u+v)) ha hd hlen
  have he:rootedWeight a (2*(u+v))≤2*(rootedWeight (2*a) u*rootedWeight (2*a) v):=by
    unfold rootedWeight
    rw [show a*(2*(u+v))=(2*a)*u+(2*a)*v by ring,Real.exp_add]
    have H:1+2*(u+v)≤2*(1+u)*(1+v):=by nlinarith [mul_nonneg hu hv]
    exact (mul_le_mul_of_nonneg_right H (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq (by ring)
  have hsq:(u+v)^2≤2*(u^2+v^2):=by nlinarith [sq_nonneg (u-v)]
  have hwu:=rootedWeight_nonneg (2*a) u hu
  have hwv:=rootedWeight_nonneg (2*a) v hv
  calc
    _≤rootedWeight a (2*(u+v))*c:=mul_le_mul_of_nonneg_right h1 hc
    _≤(2*(rootedWeight (2*a) u*rootedWeight (2*a) v))*(2*δ*(u+v)^2):=
      mul_le_mul he hcap hc (by positivity)
    _≤(2*(rootedWeight (2*a) u*rootedWeight (2*a) v))*(2*δ*(2*(u^2+v^2))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
        (by positivity)
    _=_:=by ring

variable {L R:Type*}
theorem complete_compare_sum (a δ:ℝ) (ha:0≤a) (hδ:0≤δ)
    (u:L→ℝ) (v:R→ℝ) (d c:L×R→ℝ)
    (A:L→ℝ) (B:R→ℝ)
    (hu:∀l,0≤u l) (hv:∀r,0≤v r) (hd:∀t,0≤d t) (hc:∀t,0≤c t)
    (hA:∀l,0≤A l) (hB:∀r,0≤B r)
    (hlen:∀t,d t≤2*(u t.1+v t.2)) (hcap:∀t,c t≤2*δ*(u t.1+v t.2)^2)
    (hA0:Summable (fun l=>rootedWeight (2*a) (u l)*A l))
    (hB0:Summable (fun r=>rootedWeight (2*a) (v r)*B r))
    (hA2:Summable (fun l=>rootedWeight (2*a) (u l)*A l*(u l)^2))
    (hB2:Summable (fun r=>rootedWeight (2*a) (v r)*B r*(v r)^2)):
    Summable (fun t:L×R=>rootedWeight a (d t)*c t*A t.1*B t.2) ∧
    (∑'t:L×R,rootedWeight a (d t)*c t*A t.1*B t.2)≤
       8*δ*((∑'l,rootedWeight (2*a) (u l)*A l*(u l)^2)*(∑'r,rootedWeight (2*a) (v r)*B r)+
            (∑'l,rootedWeight (2*a) (u l)*A l)*(∑'r,rootedWeight (2*a) (v r)*B r*(v r)^2)):=by
  let f0(l:L):ℝ:=rootedWeight (2*a) (u l)*A l
  let f2(l:L):ℝ:=f0 l*(u l)^2
  let g0(r:R):ℝ:=rootedWeight (2*a) (v r)*B r
  let g2(r:R):ℝ:=g0 r*(v r)^2
  have hf0(l:L):0≤f0 l:=mul_nonneg (rootedWeight_nonneg _ _ (hu l)) (hA l)
  have hf2(l:L):0≤f2 l:=mul_nonneg (hf0 l) (sq_nonneg _)
  have hg0(r:R):0≤g0 r:=mul_nonneg (rootedWeight_nonneg _ _ (hv r)) (hB r)
  have hg2(r:R):0≤g2 r:=mul_nonneg (hg0 r) (sq_nonneg _)
  obtain ⟨hs1,hb1⟩:=positive_product_sum f2 g0 hf2 hg0 hA2 hB0
  obtain ⟨hs2,hb2⟩:=positive_product_sum f0 g2 hf0 hg2 hA0 hB2
  have hmaj(t:L×R):rootedWeight a (d t)*c t*A t.1*B t.2≤8*δ*(f2 t.1*g0 t.2+f0 t.1*g2 t.2):=by
    have hh:=complete_compare_weight a δ (u t.1) (v t.2) (d t) (c t)
      ha hδ (hu _) (hv _) (hd _) (hc _) (hlen _) (hcap _)
    calc
      _≤(8*δ*(rootedWeight (2*a) (u t.1)*(u t.1)^2*rootedWeight (2*a) (v t.2)+
        rootedWeight (2*a) (u t.1)*rootedWeight (2*a) (v t.2)*(v t.2)^2))*A t.1*B t.2:=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (hA _)) (hB _)
      _=_:=by unfold f2 f0 g2 g0;ring
  have hS:Summable (fun t:L×R=>8*δ*(f2 t.1*g0 t.2+f0 t.1*g2 t.2)):=(hs1.add hs2).mul_left _
  have hf:Summable (fun t:L×R=>rootedWeight a (d t)*c t*A t.1*B t.2):=
    Summable.of_nonneg_of_le (fun t=>mul_nonneg (mul_nonneg (mul_nonneg (rootedWeight_nonneg _ _ (hd t)) (hc t)) (hA _)) (hB _)) hmaj hS
  refine ⟨hf,(hf.tsum_le_tsum hmaj hS).trans_eq ?_⟩
  rw [tsum_mul_left,hs1.tsum_add hs2,hb1,hb2]

end XuGap.ActualStationaryCompleteCompareWeight948
end
#print axioms XuGap.ActualStationaryCompleteCompareWeight948.complete_compare_weight
#print axioms XuGap.ActualStationaryCompleteCompareWeight948.complete_compare_sum
