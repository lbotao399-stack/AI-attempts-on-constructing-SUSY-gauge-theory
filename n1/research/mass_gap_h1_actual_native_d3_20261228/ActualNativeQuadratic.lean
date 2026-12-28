import XuGap.ActualDiagonalNativePair
import XuGap.ActualRapidFieldCompositePlateau
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U:Ultrafilter ℕ) (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
theorem actualNativeBounded_quadratic (A B C D R:NativeBoundedMap S e) (z w:ℂ)
    (h:∀ i, A.data i*B.data i+z • (C.data i*D.data i)=w • R.data i) :
    A.limit U S e (fun n=>(hp n).le)*B.limit U S e (fun n=>(hp n).le)+
    z • (C.limit U S e (fun n=>(hp n).le)*D.limit U S e (fun n=>(hp n).le))=
    w • R.limit U S e (fun n=>(hp n).le) := by
  apply hilbert_ext_embed
  intro u
  unfold NativeBoundedMap.limit
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    mapHilbert_embed,←map_smul,←map_add]
  congr 1
  apply (equiv U S e (fun n=>(hp n).le)).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (h i) (u.seq.val i)

-- The full smooth extension is a consequence of the same actual rapid composition theorem.
theorem actualRapidBandMap_quadratic_extension
    (T:JointSpectrum (Hilbert U S e (fun n=>(hp n).le)))
    (A B C D R:ActualRapidBandMap T.resolution) (z w:ℂ)
    (h:∀ (n:ℕ) (x:T.resolution.smooth),T.cut n x=(x:Hilbert U S e (fun n=>(hp n).le))→
      A.value T.resolution (B.linear T.resolution x)+z • C.value T.resolution (D.linear T.resolution x)=
        w • R.value T.resolution x) :
    A.linear T.resolution * B.linear T.resolution+z • (C.linear T.resolution * D.linear T.resolution)=
      w • R.linear T.resolution := by
  ext x
  change A.value T.resolution (B.linear T.resolution x)+z • C.value T.resolution (D.linear T.resolution x)=_
  have ha:=(actualRapidBandMap_composite_plateau_tendsto T A B x).add
    ((actualRapidBandMap_composite_plateau_tendsto T C D x).const_smul z)
  have hd:Tendsto (fun n:ℕ=>R.value T.resolution (actualEnergyPlateauSmooth T n x))
      atTop (𝓝 (R.value T.resolution x)):=by
    obtain ⟨K,hK,herr⟩:=actualRapidBandMap_plateau_error T R x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht:Tendsto (fun n:ℕ=>K/(1+(n:ℝ))) atTop (𝓝 0):=by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K)
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>by rw [norm_sub_rev];exact herr n) ht
  apply tendsto_nhds_unique (ha.congr' ?_) (hd.const_smul w)
  exact Eventually.of_forall fun n=>by
    have hfix:T.cut (↑(n+1:ℕ)) (actualEnergyPlateauSmooth T n x)=(actualEnergyPlateauSmooth T n x:Hilbert U S e (fun n=>(hp n).le)):=by
      change T.cut (↑(n+1:ℕ)) (actualEnergyPlateau T n x)=actualEnergyPlateau T n x
      simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using
        DFunLike.congr_fun (actualEnergyPlateau_cut T n) (x:Hilbert U S e (fun n=>(hp n).le))
    exact h (n+1) _ hfix
#print axioms XuGap.ActualUltraPreHilbert.actualNativeBounded_quadratic
#print axioms XuGap.ActualUltraPreHilbert.actualRapidBandMap_quadratic_extension
end ActualUltraPreHilbert
end XuGap
