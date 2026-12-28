import XuGap.ActualUniformSeminorm
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
def ActualGraphConverges (D:ℕ→Module.End ℂ S.resolution.smooth) (A:Module.End ℂ S.resolution.smooth):Prop:=
  ∀ m:ℕ,∀ v:S.resolution.smooth,Tendsto (fun n=>S.resolution.pieces.p m (D n v-A v)) atTop (𝓝 0)
theorem ActualGraphConverges.constant (A:Module.End ℂ S.resolution.smooth):
    ActualGraphConverges S (fun _:ℕ=>A) A:=by
  intro m v
  simp
theorem ActualGraphConverges.norm {D:ℕ→Module.End ℂ S.resolution.smooth} {A:Module.End ℂ S.resolution.smooth}
    (h:ActualGraphConverges S D A) (v:S.resolution.smooth):
    Tendsto (fun n=>(D n v:H)) atTop (𝓝 (A v:H)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g:=fun n=>2*S.resolution.pieces.p 2 (D n v-A v)) (fun _=>norm_nonneg _) (fun n=>?_) ?_
  · rw [←Submodule.coe_sub]
    exact S.resolution.norm_bound _
  · simpa using (h 2 v).const_mul 2
theorem ActualGraphConverges.add {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B):
    ActualGraphConverges S (fun n=>D n+F n) (A+B):=by
  intro m v
  refine squeeze_zero (g:=fun n=>S.resolution.pieces.p m (D n v-A v)+S.resolution.pieces.p m (F n v-B v)) (fun _=>apply_nonneg _ _) (fun n=>?_) ?_
  · rw [LinearMap.add_apply,LinearMap.add_apply,show D n v+F n v-(A v+B v)=(D n v-A v)+(F n v-B v) by abel]
    exact map_add_le_add _ _ _
  · simpa using (hD m v).add (hF m v)
theorem ActualGraphConverges.smul {D:ℕ→Module.End ℂ S.resolution.smooth} {A:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (c:ℂ):
    ActualGraphConverges S (fun n=>c • D n) (c • A):=by
  intro m v
  simp_rw [LinearMap.smul_apply,←smul_sub,map_smul_eq_mul]
  simpa using (hD m v).const_mul ‖c‖
theorem ActualGraphConverges.sub {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B):
    ActualGraphConverges S (fun n=>D n-F n) (A-B):=by
  have h:=ActualGraphConverges.add S hD (ActualGraphConverges.smul S hF (-1:ℂ))
  convert h using 1
  · funext n
    rw [sub_eq_add_neg]
    exact congrArg (fun z:Module.End ℂ S.resolution.smooth=>D n+z) (neg_one_smul ℂ (F n)).symm
  · rw [sub_eq_add_neg]
    exact congrArg (fun z:Module.End ℂ S.resolution.smooth=>A+z) (neg_one_smul ℂ B).symm
theorem ActualGraphConverges.mul {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B)
    (hU:ActualUniformSeminormRegular S D):
    ActualGraphConverges S (fun n=>D n*F n) (A*B):=by
  intro m v
  obtain ⟨k,C,hC,hb⟩:=hU m
  refine squeeze_zero (g:=fun n=>C*S.resolution.pieces.p k (F n v-B v)+S.resolution.pieces.p m (D n (B v)-A (B v))) (fun _=>apply_nonneg _ _) (fun n=>?_) ?_
  · rw [Module.End.mul_apply,Module.End.mul_apply,show D n (F n v)-A (B v)=D n (F n v-B v)+(D n (B v)-A (B v)) by rw [map_sub];abel]
    exact (map_add_le_add _ _ _).trans (add_le_add (hb n _) le_rfl)
  · simpa using ((hF k v).const_mul C).add (hD m (B v))
theorem ActualGraphConverges.shift {D:ℕ→Module.End ℂ S.resolution.smooth} {A:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (x:Momentum):
    ActualGraphConverges S (fun n=>S.shiftCore x (D n)) (S.shiftCore x A):=by
  intro m v
  change Tendsto (fun n=>S.resolution.pieces.p m (S.translate x (D n (S.translate (-x) v))-S.translate x (A (S.translate (-x) v)))) atTop (𝓝 0)
  have h (u w:S.resolution.smooth):S.translate x u-S.translate x w=S.translate x (u-w):=by
    apply Subtype.ext
    change S.U (splitPosition x) u-S.U (splitPosition x) w=S.U (splitPosition x) ((u:H)-(w:H))
    rw [map_sub]
  simp_rw [h,actualTranslate_p_eq]
  exact hD m _
theorem ActualGraphConverges.regular {D:ℕ→Module.End ℂ S.resolution.smooth} {A:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hU:ActualUniformSeminormRegular S D):
    ActualSeminormRegular S A:=by
  intro m
  obtain ⟨k,C,hC,hb⟩:=hU m
  refine ⟨k,C,hC,fun v=>?_⟩
  have h:∀ n,S.resolution.pieces.p m (A v)≤C*S.resolution.pieces.p k v+S.resolution.pieces.p m (D n v-A v):=by
    intro n
    rw [←map_neg_eq_map _ (D n v-A v)]
    calc
      _=S.resolution.pieces.p m (D n v+ -(D n v-A v)):=by congr 1;abel
      _≤_ :=(map_add_le_add _ _ _).trans (add_le_add (hb n v) le_rfl)
  have ht:Tendsto (fun n=>C*S.resolution.pieces.p k v+S.resolution.pieces.p m (D n v-A v)) atTop (𝓝 (C*S.resolution.pieces.p k v)):=by simpa using (hD m v).const_add _
  exact ge_of_tendsto ht (Eventually.of_forall h)
theorem ActualGraphConverges.eq {D:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hB:ActualGraphConverges S D B):A=B:=by
  ext v
  exact tendsto_nhds_unique (ActualGraphConverges.norm S hD v) (ActualGraphConverges.norm S hB v)
#print axioms XuGap.ActualGraphConverges.constant
#print axioms XuGap.ActualGraphConverges.norm
#print axioms XuGap.ActualGraphConverges.add
#print axioms XuGap.ActualGraphConverges.smul
#print axioms XuGap.ActualGraphConverges.sub
#print axioms XuGap.ActualGraphConverges.mul
#print axioms XuGap.ActualGraphConverges.shift
#print axioms XuGap.ActualGraphConverges.regular
#print axioms XuGap.ActualGraphConverges.eq
end XuGap
