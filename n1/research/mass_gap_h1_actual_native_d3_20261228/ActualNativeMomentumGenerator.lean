import XuGap.ActualNativeMomentumCore
import XuGap.ActualPlateauConvergence
import XuGap.ActualFiniteBandUltralimitNativePlateauProduct
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (X:ContinuumSector S L ι) (U:Ultrafilter ℕ) (e:ℕ→ℝ) (hp:∀ n,0<e n)
omit [CompleteSpace H] in
theorem actualClippedMoment_cut (T:JointSpectrum (Hilbert U S e (fun n=>(hp n).le)))
    (j:Fin 4) (m:ℕ) (E:ℝ) (h:E≤m):
    T.cut E*T.read (actualClippedMomentum j m)=T.read (momentumSymbol j E) :=by
  change T.read (energySymbol E)*T.read (actualClippedMomentum j m)=_
  rw [←T.mul (energySymbol_bounded _) (actualClippedMomentum_bounded _ _)]
  apply T.congr ((energySymbol_bounded _).product (actualClippedMomentum_bounded _ _)) (momentum_bounded _ _)
  intro p hf
  by_cases he:p.1≤E
  · simp [energySymbol,momentumSymbol,he,hf,actualClippedMomentum_eq j m p hf (he.trans h)]
  · simp [energySymbol,momentumSymbol,he]

theorem actualNativeP_generator (j:Fin 4) :
    IsTranslationGenerator (actualJointSpectrum U S e (fun n=>(hp n).le) hp) j
      ((actualNativePMap X U e hp j).linear _) :=by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let A:=actualNativePMap X U e hp j
  intro E hE x
  change T.cut E (A.value T.resolution x)=T.read (momentumSymbol j E) x
  have hd:Tendsto (fun n:ℕ=>A.value T.resolution (actualEnergyPlateauSmooth T n x))
    atTop (𝓝 (A.value T.resolution x)):=by
    obtain ⟨K,hK,herr⟩:=actualRapidBandMap_plateau_error T A x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht:Tendsto (fun n:ℕ=>K/(1+(n:ℝ))) atTop (𝓝 0):=by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>by rw [norm_sub_rev];exact herr n) ht
  have h1: Tendsto (fun n:ℕ=>T.cut E (A.value T.resolution (actualEnergyPlateauSmooth T n x)))
    atTop (𝓝 (T.cut E (A.value T.resolution x))):=(T.cut E).continuous.continuousAt.tendsto.comp hd
  have h2: Tendsto (fun n:ℕ=>T.read (momentumSymbol j E) (actualEnergyPlateauSmooth T n x))
    atTop (𝓝 (T.read (momentumSymbol j E) x)):=
      (T.read (momentumSymbol j E)).continuous.continuousAt.tendsto.comp (actualEnergyPlateau_tendsto T x)
  apply tendsto_nhds_unique (h1.congr' ?_) h2
  obtain ⟨N,hN⟩:=exists_nat_ge E
  filter_upwards [eventually_ge_atTop N] with n hn
  let y:=actualEnergyPlateauSmooth T n x
  let m:=n+2
  have hy:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg _) y=(y:Hilbert U S e (fun n=>(hp n).le)):=
    DFunLike.congr_fun (nativePlateau_aux_upper U S e (fun n=>(hp n).le) hp n) (x:Hilbert U S e (fun n=>(hp n).le))
  change T.cut E (A.value T.resolution y)=T.read (momentumSymbol j E) y
  unfold A
  rw [actualNativeP_aux X U e hp j m y hy,←ContinuousLinearMap.mul_apply]
  change (T.cut E*T.read (actualClippedMomentum j m)) y=T.read (momentumSymbol j E) y
  rw [actualClippedMoment_cut U (S:=S) e hp T j m E (hN.trans (by exact_mod_cast (show N≤m by omega)))]

#print axioms XuGap.ActualUltraPreHilbert.actualClippedMoment_cut
#print axioms XuGap.ActualUltraPreHilbert.actualNativeP_generator
end ActualUltraPreHilbert
end XuGap
