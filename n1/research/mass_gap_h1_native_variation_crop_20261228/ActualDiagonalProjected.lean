import XuGap.ActualDiagonalOp
import XuGap.ActualPlateauConvergence
import XuGap.ActualFiniteBandUltralimitNativePlateauProduct
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U:Ultrafilter ℕ) (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
variable (A:ActualDiagonalOp S e)
theorem actualDiagonal_input_stable (l m i:ℕ) (hl:l≤m):
    (A.blocks hp).data l m i=(A.blocks hp).data l l i:=by
  apply ContinuousLinearMap.ext
  intro v
  unfold ActualDiagonalOp.blocks actualDiagonalBlocks
  simp only [actualOriginalNativeBlocks_apply]
  rw [A.cut i l (by positivity)]
  have h:originalSmoothCut S (e i*l) (originalSmoothCut S (e i*m) v)=
    originalSmoothCut S (e i*l) v:=by
    apply Subtype.ext
    change S.cut (e i*l) (S.cut (e i*m) v)=_
    rw [←ContinuousLinearMap.mul_apply,S.nested (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (hp i).le)]
    rfl
  rw [h,actualDiagonal_preserve_original S e A.F A.cut l i v]

theorem actualDiagonal_limit_input_stable (l m:ℕ) (hl:l≤m):
    nativeLimitBlock U S e (fun n=>(hp n).le) (A.blocks hp) l m=
      nativeLimitBlock U S e (fun n=>(hp n).le) (A.blocks hp) l l:=by
  apply hilbert_ext_embed
  intro x
  unfold nativeLimitBlock
  simp only [mapHilbert_embed]
  congr 1
  apply (equiv U S e (fun n=>(hp n).le)).injective
  apply Subtype.ext
  funext i
  change (A.blocks hp).data l m i (x.seq.val i)=(A.blocks hp).data l l i (x.seq.val i)
  rw [actualDiagonal_input_stable S e hp A l m i hl]

theorem actualDiagonal_projected_aux (l m:ℕ) (hl:l≤m)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))):
    scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l) ((A.rapid hp U).value _ x)=
      nativeLimitBlock U S e (fun n=>(hp n).le) (A.blocks hp) l l x :=by
  have h:=actualDiagonal_core_exact U S e hp A.F A.degree A.raw A.cut m x hx
  change (A.rapid hp U).value _ x=nativeLimitBlock U S e _ (A.blocks hp) m m x at h
  rw [h,←ContinuousLinearMap.mul_apply,nativeLimitBlock_left U S e _ _ hl,
    actualDiagonal_limit_input_stable U S e hp A l m hl]

theorem actualDiagonal_projected (l:ℕ)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth):
    scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l) ((A.rapid hp U).value _ x)=
      nativeLimitBlock U S e (fun n=>(hp n).le) (A.blocks hp) l l x :=by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let F:=A.rapid hp U
  let P:=scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l)
  let B:=nativeLimitBlock U S e (fun n=>(hp n).le) (A.blocks hp) l l
  have hd:Tendsto (fun n:ℕ=>F.value T.resolution (actualEnergyPlateauSmooth T n x))
      atTop (𝓝 (F.value T.resolution x)):=by
    obtain ⟨K,hK,herr⟩:=actualRapidBandMap_plateau_error T F x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht:Tendsto (fun n:ℕ=>K/(1+(n:ℝ))) atTop (𝓝 0):=by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K)
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>by rw [norm_sub_rev];exact herr n) ht
  have h1:=P.continuous.continuousAt.tendsto.comp hd
  have h2:=B.continuous.continuousAt.tendsto.comp (actualEnergyPlateau_tendsto T x)
  apply tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_ge_atTop l] with n hn
  exact actualDiagonal_projected_aux U S e hp A l (n+2) (by omega) (actualEnergyPlateauSmooth T n x)
    (DFunLike.congr_fun (nativePlateau_aux_upper U S e (fun n=>(hp n).le) hp n) (x:Hilbert U S e (fun n=>(hp n).le)))

#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_projected_aux
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_input_stable
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_limit_input_stable
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_projected
end ActualUltraPreHilbert
end XuGap
