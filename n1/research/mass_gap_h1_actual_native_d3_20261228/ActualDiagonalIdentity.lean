import XuGap.ActualDiagonalOp
import XuGap.ActualPlateauConvergence
import XuGap.ActualNativeChargeRaw
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
def actualDiagonalOne : ActualDiagonalOp S e where
  F:=fun _=>1
  degree:=0
  cut:=by intros; rfl
  raw:=actualDiagonal_rawEq13 S e hp (fun _=>1) (by intros;rfl) (C:=1) zero_le_one 0 (by simp)

def actualDiagonalZero : ActualDiagonalOp S e where
  F:=fun _=>0
  degree:=0
  cut:=by intros;simp
  raw:=actualDiagonal_rawEq13 S e hp (fun _=>0) (by intros;simp) (C:=1) zero_le_one 0 (by simp)

theorem actualDiagonalOne_block (m:ℕ):
    ((actualDiagonalOne S e hp).block hp m).limit U S e (fun n=>(hp n).le)=
      scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) :=by
  apply hilbert_ext_embed
  intro u
  unfold NativeBoundedMap.limit scaledCut
  simp only [mapHilbert_embed]
  congr 1
  apply (equiv U S e (fun n=>(hp n).le)).injective
  apply Subtype.ext
  funext i
  change ((actualDiagonalOne S e hp).block hp m).data i (u.seq.val i)=S.cut (e i*m) (u.seq.val i)
  rw [ActualDiagonalOp.block_apply]
  rfl

theorem actualDiagonalOne_aux (m:ℕ)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))):
    ((actualDiagonalOne S e hp).rapid hp U).value _ x=(x:Hilbert U S e (fun n=>(hp n).le)):=by
  let A:=actualDiagonalOne S e hp
  have h:=actualDiagonal_core_exact U S e hp A.F A.degree A.raw A.cut m x hx
  change (A.rapid hp U).value _ x=(A.block hp m).limit U S e _ x at h
  exact h.trans ((DFunLike.congr_fun (actualDiagonalOne_block S e hp U m) (x:Hilbert U S e (fun n=>(hp n).le))).trans hx)

theorem actualDiagonalOne_native : (actualDiagonalOne S e hp).native hp U=1:=by
  let A:=actualDiagonalOne S e hp
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (A.rapid hp U).value T.resolution x=(x:Hilbert U S e (fun n=>(hp n).le))
  have hd:Tendsto (fun n:ℕ=>(A.rapid hp U).value T.resolution (actualEnergyPlateauSmooth T n x))
      atTop (𝓝 ((A.rapid hp U).value T.resolution x)):=by
    obtain ⟨K,hK,herr⟩:=actualRapidBandMap_plateau_error T (A.rapid hp U) x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht:Tendsto (fun n:ℕ=>K/(1+(n:ℝ))) atTop (𝓝 0):=by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K)
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>by rw [norm_sub_rev];exact herr n) ht
  have ht:=actualEnergyPlateau_tendsto T x
  apply tendsto_nhds_unique (hd.congr' ?_) ht
  exact Eventually.of_forall (fun n=>actualDiagonalOne_aux S e hp U (n+2) (actualEnergyPlateauSmooth T n x)
    (DFunLike.congr_fun (nativePlateau_aux_upper U S e (fun n=>(hp n).le) hp n) (x:Hilbert U S e (fun n=>(hp n).le))))

#print axioms XuGap.ActualUltraPreHilbert.actualDiagonalOne_aux
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonalOne_block
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonalOne_native
end ActualUltraPreHilbert
end XuGap
