import XuGap.ActualClippedMomentum
import XuGap.ActualNativeChargeRaw
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (X:ContinuumSector S L ι) (e:ℕ→ℝ) (hp:∀ n,0<e n)
include hp in
theorem actualOriginalP_cut_read (j:Fin 4) (m i:ℕ) (v:H) :
    (actualOriginalP X e j i (originalSmoothCut S (e i*m) v):H)=
      (↑((e i)⁻¹):ℂ) • S.read (momentumSymbol j (e i*m)) v := by
  let x:=originalSmoothCut S (e i*m) v
  have hx:S.cut (e i*m) x=(x:H):=by
    change S.cut (e i*m) (S.cut (e i*m) v)=S.cut (e i*m) v
    rw [←ContinuousLinearMap.mul_apply,S.nested le_rfl]
  have h0:0≤e i*(m:ℝ):=mul_nonneg (hp i).le (Nat.cast_nonneg _)
  have hg:=X.generator_map j (S.cut (e i*m)) x x hx.symm
    (fun t=>(S.U_cut _ _).symm)
  change (↑((e i)⁻¹):ℂ) • (X.fields.susy.P j x:H)=_
  rw [hg,X.generators j _ h0 x]
  congr 1
  change S.read (momentumSymbol j (e i*m)) (S.cut (e i*m) v)=_
  rw [←ContinuousLinearMap.mul_apply]
  change (S.read (momentumSymbol j (e i*m))*S.read (energySymbol (e i*m))) v=_
  rw [← S.mul (momentum_bounded _ _) (energySymbol_bounded _)]
  congr 2
  funext p
  unfold momentumSymbol
  split
  next hh => simp [energySymbol,hh.2]
  next hh => simp

omit [CompleteSpace H] in
include hp in
theorem actualClipped_rescale_cut (j:Fin 4) (m i:ℕ):
    S.read (auxSymbol (actualClippedMomentum j m) (e i))*S.cut (e i*m)=
      (↑((e i)⁻¹):ℂ) • S.read (momentumSymbol j (e i*m)) := by
  change S.read (auxSymbol (actualClippedMomentum j m) (e i))*S.read (energySymbol (e i*m))=_
  rw [←S.mul (auxSymbol_bounded (actualClippedMomentum_bounded _ _) _) (energySymbol_bounded _),
    ←S.scale _ (momentum_bounded _ _)]
  have hscale:BoundedSymbol (fun p=>↑((e i)⁻¹)*momentumSymbol j (e i*m) p):=
    (show BoundedSymbol (fun _ : FourMomentum=> (↑((e i)⁻¹):ℂ)) from ⟨measurable_const,‖(↑((e i)⁻¹):ℂ)‖,fun _=>le_rfl⟩).product (momentum_bounded _ _)
  apply S.congr ((auxSymbol_bounded (actualClippedMomentum_bounded _ _) _).product (energySymbol_bounded _)) hscale
  intro p hf
  by_cases h:p.1≤e i*(m:ℝ)
  · have hpos:0≤(e i)⁻¹:=inv_nonneg.mpr (hp i).le
    have hr:‖(((e i)⁻¹ • p):FourMomentum).2‖≤(((e i)⁻¹ • p):FourMomentum).1:=by
      change ‖(e i)⁻¹ • p.2‖≤(e i)⁻¹*p.1
      rw [norm_smul,Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left hf hpos
    have hm:(((e i)⁻¹ • p):FourMomentum).1≤m:=by
      change (e i)⁻¹*p.1≤_
      calc
        _ ≤ (e i)⁻¹*(e i*(m:ℝ)):=mul_le_mul_of_nonneg_left h hpos
        _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ (hp i).ne',one_mul]
    simp [auxSymbol,actualClippedMomentum_eq _ _ _ hr hm,momentumSymbol,energySymbol,h,hf]
    norm_cast
    unfold component
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
    ring_nf
  · simp [energySymbol,h,momentumSymbol]
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalP_cut_read
#print axioms XuGap.ActualUltraPreHilbert.actualClipped_rescale_cut
end ActualUltraPreHilbert
end XuGap
