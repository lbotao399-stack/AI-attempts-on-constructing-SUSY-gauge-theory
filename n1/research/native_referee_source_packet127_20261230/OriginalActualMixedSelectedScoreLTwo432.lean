import OriginalActualMixedSelectedLogDensity432
import OriginalActualMixedHeldLogPrice432
import Mathlib.Tactic
/-! Actual complete selected density score on its common physical
Gaussian marginal: literal original C,m,Q and fixed held source a.
No new free log jet and no separate Gaussian for derivative marks. -/
noncomputable section
open Matrix MeasureTheory Set
open scoped BigOperators ENNReal
namespace XuGap.OriginalActualMixedSelectedScoreLTwo432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedCovarianceDerived851 OriginalActualMixedSelectedHeld432
 OriginalActualMixedHeldLog432 OriginalActualMixedHeldLogBell432
 OriginalActualMixedSelectedLogDensity432 OriginalActualMixedHeldLogPrice432
 OriginalActualHeldMixedBell432
 OriginalActualHeldScorePrice432
 OriginalActualMixedHeldScalar432
variable {M:Type*}{I G R H:Type}[Fintype G][DecidableEq G][Fintype R]
 [Fintype I][DecidableEq I][Fintype H]

def physicalF (α:ℂ)(w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:(I→ℝ)→List M→I→ℝ)
    (j:(I→ℝ)→H→List M→ℝ)(p:List M)(z:I→ℝ):ℂ:=
  actualSelectedLogJets α w (fun q _=>F q) O J g (fun q _=>a z q)
    z (fun h q _=>j z h q) p 0

def price (α:ℂ)(k:ℕ)(K D V Jinv Jder:ℝ):ℝ:=
    1+(2:ℝ)^k*((Fintype.card I:ℝ)*K*D)/2+
    ‖α‖*(2:ℝ)^k*((2:ℝ)^k*K*V)+
    (Fintype.card H:ℝ)*(2:ℝ)^k*Jinv*Jder

theorem actual_selected_score_bound
    (α:ℂ)(w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:(I→ℝ)→List M→I→ℝ)
    (j:(I→ℝ)→H→List M→ℝ)(l p:List M)(hp:p≠[])(hlen:p.length≤l.length)
    (K D V Jinv Jder:ℝ)(z:I→ℝ)
    (hC:∀u,u.length≤l.length→RC (selectedCovMixed w F O u) D)
    (hQ:∀u,u.length≤l.length→RC (selectedHeldInverseMixed w F O u) K)
    (hV:0≤V)(hJi:0≤Jinv)(hJd:0≤Jder)
    (hZ:∀u,u.length≤l.length→energy (selectedHeldZMixed w F O J g (a z) z u)≤V*(1+energy z))
    (hji:∀h u,u.length≤l.length→|mixedScalarInv (j z h) u|≤Jinv)
    (hjd:∀h u,u.length≤l.length→|j z h u|≤Jder):
    ‖physicalF α w F O J g a j p z‖≤(price (I:=I) (H:=H) α l.length K D V Jinv Jder)*(1+energy z):=by
  have hpp: p.dropLast.length+1=p.length:=by
    have := congrArg List.length (List.dropLast_append_getLast hp)
    simpa using this
  have ht:=actual_mixed_log_price α (selectedCovMixed w F O) (selectedHeldInverseMixed w F O)
    (selectedHeldZMixed w F O J g (a z) z) (j z) p.dropLast (p.getLast hp)
      K D V Jinv Jder z
      (fun u hu=>hC u (by omega)) (fun u hu=>hQ u (by omega)) hV hJi hJd
      (fun u hu=>hZ u (by omega)) (fun h u hu=>hji h u (by omega)) (fun h u hu=>hjd h u (by omega))
  unfold physicalF actualSelectedLogJets fullLogJets
  rw [dif_neg hp]
  apply ht.trans
  have hK:0≤K:=(hQ [] (by simp)).nonneg
  have hD:0≤D:=(hC [] (by simp)).nonneg
  have hE:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hpow:(2:ℝ)^p.dropLast.length≤2^l.length:=pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow':(2:ℝ)^(p.dropLast.length+1)≤2^l.length:=pow_le_pow_right₀ (by norm_num) (by omega)
  unfold price
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have h1:=mul_le_mul_of_nonneg_right hpow (show 0≤(Fintype.card I:ℝ)*K*D by positivity)
  have h2:=mul_le_mul hpow' hpow' (by positivity) (by positivity)
  have h3:=mul_le_mul_of_nonneg_right h2 (show 0≤‖α‖*K*V by positivity)
  have h4:=mul_le_mul_of_nonneg_right hpow (show 0≤(Fintype.card H:ℝ)*Jinv*Jder by positivity)
  nlinarith

end XuGap.OriginalActualMixedSelectedScoreLTwo432
#print axioms XuGap.OriginalActualMixedSelectedScoreLTwo432.actual_selected_score_bound
