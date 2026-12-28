import XuGap.ActualSpectralPlateauMoment
import XuGap.ActualFiniteBandUltralimitActualCuts
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
section NativeEnergyMoments
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ n, 0 < e n)

theorem nativeMoment_component (n : ℕ) :
    (actualJointSpectrum U S e he hp).read (actualPlateauMoment n) =
      auxRead U S e he (actualPlateauMoment n) (actualPlateauMoment_bounded n) ((n:ℝ)+1)
        (actualPlateauMoment_bound n) := by
  rw [actualJointSpectrum_continuous U S e he hp _ _ (actualPlateauMoment_continuous n)]
  exact readBounded_eq U S e he _ _ ((n:ℝ)+1) (actualPlateauMoment_bound n)

theorem nativeMoment_aux_agreement (n : ℕ) (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he n (Nat.cast_nonneg n) x = (x:Hilbert U S e he)) :
    (actualEnergyGenerator (actualJointSpectrum U S e he hp) x:Hilbert U S e he) =
      auxRead U S e he (actualPlateauMoment n) (actualPlateauMoment_bounded n) ((n:ℝ)+1)
        (actualPlateauMoment_bound n) x := by
  rw [← nativeMoment_component U S e he hp]
  apply actualEnergyGenerator_plateau
  let T := actualJointSpectrum U S e he hp
  have h := actualAuxCut_left_sandwich U S e he T (actualJointSpectrum_continuous U S e he hp)
    n (Nat.cast_nonneg n) hp
  calc
    _ = T.cut n (scaledCut U S e he n (Nat.cast_nonneg n) x) := by rw [hx]
    _ = _ := (DFunLike.congr_fun h (x:Hilbert U S e he)).trans hx

theorem nativeMoment_commutes_aux (n l : ℕ) :
    (actualJointSpectrum U S e he hp).read (actualPlateauMoment n) *
      scaledCut U S e he l (Nat.cast_nonneg l) =
      scaledCut U S e he l (Nat.cast_nonneg l) *
        (actualJointSpectrum U S e he hp).read (actualPlateauMoment n) := by
  rw [nativeMoment_component U S e he hp]
  apply hilbert_ext_embed
  intro u
  unfold auxRead scaledCut
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  change S.read (auxSymbol (actualPlateauMoment n) (e i)) (S.cut (e i*l) (u.seq.val i)) =
    S.cut (e i*l) (S.read (auxSymbol (actualPlateauMoment n) (e i)) (u.seq.val i))
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
  congr 1
  change S.read (auxSymbol (actualPlateauMoment n) (e i))*S.read (energySymbol (e i*l)) =
    S.read (energySymbol (e i*l))*S.read (auxSymbol (actualPlateauMoment n) (e i))
  rw [← S.mul (auxSymbol_bounded (actualPlateauMoment_bounded n) _) (energySymbol_bounded _),
    ← S.mul (energySymbol_bounded _) (auxSymbol_bounded (actualPlateauMoment_bounded n) _)]
  congr 1
  funext p
  exact mul_comm _ _

theorem nativeMoment_aux_projected (l : ℕ) (x : (actualJointSpectrum U S e he hp).resolution.smooth) :
    scaledCut U S e he l (Nat.cast_nonneg l) (actualEnergyGenerator (actualJointSpectrum U S e he hp) x) =
      (actualJointSpectrum U S e he hp).read (actualPlateauMoment l)
        (scaledCut U S e he l (Nat.cast_nonneg l) x) := by
  let T := actualJointSpectrum U S e he hp
  let P := scaledCut U S e he l (Nat.cast_nonneg l)
  have h1 : P*T.cut l=P :=
    (actualAuxCut_sandwich_reverse U S e he T (actualJointSpectrum_continuous U S e he hp)
      l 1 (Nat.cast_nonneg l) (by norm_num) hp).1
  have hm : T.read (actualPlateauMoment l)*T.cut l = T.HP l := by
    change T.read (actualPlateauMoment l)*T.read (energySymbol l) = _
    rw [← T.mul (actualPlateauMoment_bounded l) (energySymbol_bounded _)]
    change T.read (fun p => actualPlateauMoment l p*energySymbol l p) =
      T.read (fun p => (firstMoment l p:ℂ))
    congr 1
    funext p
    by_cases h : p.1 ≤ (l:ℝ)
    · rw [actualPlateauMoment,upperEnergyRamp_one _ _ _ h]
      simp [firstMoment,energySymbol,h]
    · simp [energySymbol,firstMoment,h]
  change P (actualEnergyGenerator T x) = T.read (actualPlateauMoment l) (P x)
  calc
    _ = P (T.cut l (actualEnergyGenerator T x)) := by rw [← ContinuousLinearMap.mul_apply,h1]
    _ = P (T.HP l x) := by rw [actualEnergyGenerator_cut T l x]
    _ = P (T.read (actualPlateauMoment l) (T.cut l x)) := by
      exact congrArg P ((DFunLike.congr_fun hm (x:Hilbert U S e he)).symm)
    _ = T.read (actualPlateauMoment l) (P x) := by
      have hc : T.read (actualPlateauMoment l)*P = P*T.read (actualPlateauMoment l) :=
        nativeMoment_commutes_aux U S e he hp l l
      calc
        _ = T.read (actualPlateauMoment l) (P (T.cut l x)) :=
          DFunLike.congr_fun hc.symm (T.cut l x)
        _ = _ := congrArg (T.read (actualPlateauMoment l)) (DFunLike.congr_fun h1 (x:Hilbert U S e he))

#print axioms XuGap.ActualUltraPreHilbert.nativeMoment_component
#print axioms XuGap.ActualUltraPreHilbert.nativeMoment_aux_agreement
#print axioms XuGap.ActualUltraPreHilbert.nativeMoment_commutes_aux
#print axioms XuGap.ActualUltraPreHilbert.nativeMoment_aux_projected
end ActualUltraPreHilbert
end NativeEnergyMoments
end XuGap
