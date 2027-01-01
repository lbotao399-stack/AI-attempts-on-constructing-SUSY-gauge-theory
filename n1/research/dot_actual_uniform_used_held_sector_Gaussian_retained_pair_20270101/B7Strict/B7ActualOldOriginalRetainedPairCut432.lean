import B7ActualOldOriginalRetainedPlusActual432

/-! Actual original normalized plus pair on the true auxiliary P geometry,
and analogous A plus pair, reduce independently to exact cut-fixed Haar
integrals with the very same original contact-subtracted observer. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap LatticeGap.Xi GoT XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldVacuumTwoCut B7ActualOldOriginalA B7ActualOldOriginalP
open scoped Matrix BigOperators

def castObs {n m:ℕ}(h:n=m)(O:Obs n):Obs m:=h ▸ O

theorem castObs_invariant {n m:ℕ}[NeZero n][NeZero m]
    (h:n=m)(O:Obs n)(hO:∀g:Site n→SU2,obsGauge g O=O):
    ∀g:Site m→SU2,obsGauge g (castObs h O)=castObs h O:=by
  subst m
  exact hO

theorem magnetic_constIntegral_cast {n m:ℕ}[NeZero n][NeZero m]
    (h:n=m)(β t:ℝ)(O:Obs n):
    Magnetic.integral β t (fun _=>O)=Magnetic.integral β t (fun _=>castObs h O):=by
  subst m
  rfl

theorem magnetic_vacuum_cast {n m:ℕ}[NeZero n][NeZero m]
    (h:n=m)(β t:ℝ):Magnetic.vacuum n β t=Magnetic.vacuum m β t:=by
  subst m
  rfl

theorem A_constIntegral_cast {n m:ℕ}[NeZero n][NeZero m]
    (h:n=m)(β t:ℝ)(O:Obs n):
    (∫ U:Config n,(gaugeDensity β U:ℂ)*LatticeGap.berezin U t O ∂linkMeasure n)=
    ∫ V:Config m,(gaugeDensity β V:ℂ)*LatticeGap.berezin V t (castObs h O) ∂linkMeasure m:=by
  subst m
  rfl

theorem A_denominator_cast {n m:ℕ}[NeZero n][NeZero m]
    (h:n=m)(β t:ℝ):denominator (n:=n) β t=denominator (n:=m) β t:=by
  subst m
  rfl

variable (Q:ℕ)(hQ:2≤Q)[NeZero (2*Q)]

theorem actual_P_pair_cut {P:Programme}(X:Auxiliary P)(i N:ℕ)(f g:Test)
    (hn:X.size N=2*Q):
    X.pair i N f g=
      let O:=castObs hn (X.plus i N f (fun _=>1)*X.plus i N g (fun _=>1))
      (∫ R,(Magnetic.gaugeDensity (P.tr.β i N) (cutFixedConfig Q hQ R):ℂ)*
        Magnetic.berezin (cutFixedConfig Q hQ R) 0 O ∂restMeasure Q hQ)/
      (∫ R,(Magnetic.gaugeDensity (P.tr.β i N) (cutFixedConfig Q hQ R):ℂ)*
        Magnetic.berezin (cutFixedConfig Q hQ R) 0 1 ∂restMeasure Q hQ):=by
  dsimp only
  unfold Auxiliary.pair Magnetic.expect
  have hO:(fun U:Config (X.size N)=>X.plus i N f U*X.plus i N g U)=
      fun _=>X.plus i N f (fun _=>1)*X.plus i N g (fun _=>1):=by
    funext U
    rw [actual_plusP_constant X i N f U (fun _=>1),actual_plusP_constant X i N g U (fun _=>1)]
  rw [hO,magnetic_constIntegral_cast hn,magnetic_vacuum_cast hn,
      actual_original_P_bare_cut_remove_allMass Q hQ]
  rw [actual_P_constObserver_cut_remove Q hQ]
  apply castObs_invariant hn
  intro u
  rw [map_mul,actual_plusP_obsGauge,actual_plusP_obsGauge]

theorem actual_A_pair_cut {P:Programme}(X:Auxiliary P)(i N:ℕ)(f g:Test)
    (hn:P.tr.size i N=2*Q):
    LatticeGap.expect (P.tr.β i N) (P.tr.m i N)
      (fun U=>plusA X i N f U*plusA X i N g U)=
      let O:=castObs hn (plusA X i N f (fun _=>1)*plusA X i N g (fun _=>1))
      (∫ R,(gaugeDensity (P.tr.β i N) (cutFixedConfig Q hQ R):ℂ)*
        LatticeGap.berezin (cutFixedConfig Q hQ R) (P.tr.m i N) O ∂restMeasure Q hQ)/
      (∫ R,(gaugeDensity (P.tr.β i N) (cutFixedConfig Q hQ R):ℂ)*
        vacuum (cutFixedConfig Q hQ R) (P.tr.m i N) ∂restMeasure Q hQ):=by
  dsimp only
  unfold LatticeGap.expect
  have hO:(fun U:Config (P.tr.size i N)=>plusA X i N f U*plusA X i N g U)=
      fun _=>plusA X i N f (fun _=>1)*plusA X i N g (fun _=>1):=by
    funext U
    rw [actual_plusA_constant X i N f U (fun _=>1),actual_plusA_constant X i N g U (fun _=>1)]
  rw [hO,A_constIntegral_cast hn,A_denominator_cast hn,
      actual_original_A_bare_cut_remove_allMass Q hQ]
  rw [actual_A_constObserver_cut_remove Q hQ]
  apply castObs_invariant hn
  intro u
  rw [map_mul,actual_plusA_obsGauge,actual_plusA_obsGauge]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_P_pair_cut
#print axioms B7ActualOldOriginalObsGauge.actual_A_pair_cut
