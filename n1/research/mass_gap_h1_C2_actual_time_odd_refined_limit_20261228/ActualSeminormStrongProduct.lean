import XuGap.ActualUniformSeminorm
noncomputable section
open Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
def ActualSeminormStrongLimit (D:ℕ→Module.End ℂ S.resolution.smooth)
    (A:Module.End ℂ S.resolution.smooth):Prop:=
  ∀ p:ℕ,∀ v:S.resolution.smooth,Tendsto
    (fun n=>S.resolution.pieces.p p (D n v-A v)) atTop (𝓝 0)
theorem ActualSeminormStrongLimit.mul {D F:ℕ→Module.End ℂ S.resolution.smooth}
    {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D)
    (hd:ActualSeminormStrongLimit S D A) (hf:ActualSeminormStrongLimit S F B):
    ActualSeminormStrongLimit S (fun n=>D n*F n) (A*B):=by
  intro p v
  obtain ⟨q,C,hC,h⟩:=hD p
  have ht: Tendsto (fun n=>C*S.resolution.pieces.p q (F n v-B v)+
      S.resolution.pieces.p p (D n (B v)-A (B v))) atTop (𝓝 0):=by
    simpa using ((hf q v).const_mul C).add (hd p (B v))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n=>apply_nonneg _ _
  · apply Eventually.of_forall
    intro n
    simp only [Module.End.mul_apply]
    have he:D n (F n v)-A (B v)=D n (F n v-B v)+(D n (B v)-A (B v)):=by
      rw [map_sub];abel
    rw [he]
    exact (map_add_le_add _ _ _).trans (add_le_add_right (h n _) _)
theorem ActualSeminormStrongLimit.add {D F:ℕ→Module.End ℂ S.resolution.smooth}
    {A B:Module.End ℂ S.resolution.smooth}
    (hd:ActualSeminormStrongLimit S D A) (hf:ActualSeminormStrongLimit S F B):
    ActualSeminormStrongLimit S (fun n=>D n+F n) (A+B):=by
  intro p v
  have ht:Tendsto (fun n=>S.resolution.pieces.p p (D n v-A v)+
      S.resolution.pieces.p p (F n v-B v)) atTop (𝓝 0):=by simpa using (hd p v).add (hf p v)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n=>apply_nonneg _ _
  · apply Eventually.of_forall
    intro n
    simp only [LinearMap.add_apply]
    rw [show D n v+F n v-(A v+B v)=D n v-A v+(F n v-B v) by abel]
    exact map_add_le_add _ _ _
theorem ActualSeminormStrongLimit.smul {D:ℕ→Module.End ℂ S.resolution.smooth}
    {A:Module.End ℂ S.resolution.smooth}
    (hd:ActualSeminormStrongLimit S D A) (z:ℂ):
    ActualSeminormStrongLimit S (fun n=>z • D n) (z • A):=by
  intro p v
  simp only [LinearMap.smul_apply,←smul_sub,map_smul_eq_mul]
  simpa using (hd p v).const_mul ‖z‖
theorem ActualSeminormStrongLimit.hilbert {D:ℕ→Module.End ℂ S.resolution.smooth}
    {A:Module.End ℂ S.resolution.smooth}
    (hd:ActualSeminormStrongLimit S D A) (v:S.resolution.smooth):
    Tendsto (fun n=>(D n v:H)) atTop (𝓝 (A v:H)):=by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm]
  have ht:Tendsto (fun n=>2*S.resolution.pieces.p 2 (D n v-A v)) atTop (𝓝 0):=by
    simpa using (hd 2 v).const_mul (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n=>norm_nonneg _
  · exact Eventually.of_forall fun n=>S.resolution.norm_bound (D n v-A v)
#print axioms XuGap.ActualSeminormStrongLimit.mul
#print axioms XuGap.ActualSeminormStrongLimit.add
#print axioms XuGap.ActualSeminormStrongLimit.smul
#print axioms XuGap.ActualSeminormStrongLimit.hilbert
end XuGap
