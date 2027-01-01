import B7ActualOldOriginalAPInteriorQuotientLaw432

/-! Literal original target retained plus pair, with actual profiles,
physical scaling and contact subtraction transported independently through
actual A and P gauge maps to the same interior-tree free Haar section. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap LatticeGap.Xi GoT XuGap.ActualFiniteSU2OverlapU01 MeasureTheory LatticeDag.Exchange
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_A_interior_bare_denominator (β m:ℝ):denominator (n:=n) β m=
    ∫r,(gaugeDensity β (fillInteriorFree r):ℂ)*vacuum (fillInteriorFree r) m ∂interiorFreeMeasure (n:=n):=by
  unfold denominator
  have hh:=actual_A_interior_constObserver (n:=n) β m (1:Obs n) (fun _=>map_one _)
  have he:∀U:Config n,LatticeGap.berezin U m 1=vacuum U m:=by
    intro U;rw [berezin_eq,←mon_nil,berezinOf_mon]
    unfold vacuum pfaffianOrdered
    congr 1;funext j;exact j.elim0
  simpa only [he] using hh

theorem actual_P_interior_bare_denominator (β m:ℝ):Magnetic.vacuum n β m=
    ∫r,(Magnetic.gaugeDensity β (fillInteriorFree r):ℂ)*Magnetic.berezin (fillInteriorFree r) m 1 ∂interiorFreeMeasure (n:=n):=by
  exact actual_P_interior_constObserver (n:=n) β m (1:Obs n) (fun _=>map_one _)

theorem actual_P_pair_interior {P:Programme}(X:Auxiliary P)(i N:ℕ)(f g:Test)(hn:X.size N=n):
    X.pair i N f g=
      let O:=castObs hn (X.plus i N f (fun _=>1)*X.plus i N g (fun _=>1))
      (∫r,(Magnetic.gaugeDensity (P.tr.β i N) (fillInteriorFree r):ℂ)*
        Magnetic.berezin (fillInteriorFree r) 0 O ∂interiorFreeMeasure (n:=n))/
      (∫r,(Magnetic.gaugeDensity (P.tr.β i N) (fillInteriorFree r):ℂ)*
        Magnetic.berezin (fillInteriorFree r) 0 1 ∂interiorFreeMeasure (n:=n)):=by
  dsimp only
  unfold Auxiliary.pair Magnetic.expect
  have hO:(fun U:Config (X.size N)=>X.plus i N f U*X.plus i N g U)=
      fun _=>X.plus i N f (fun _=>1)*X.plus i N g (fun _=>1):=by
    funext U
    rw [actual_plusP_constant X i N f U (fun _=>1),actual_plusP_constant X i N g U (fun _=>1)]
  rw [hO,magnetic_constIntegral_cast hn,magnetic_vacuum_cast hn,actual_P_interior_bare_denominator]
  rw [actual_P_interior_constObserver]
  apply castObs_invariant hn
  intro u
  rw [map_mul,actual_plusP_obsGauge,actual_plusP_obsGauge]

theorem actual_A_pair_interior {P:Programme}(X:Auxiliary P)(i N:ℕ)(f g:Test)(hn:P.tr.size i N=n):
    LatticeGap.expect (P.tr.β i N) (P.tr.m i N) (fun U=>plusA X i N f U*plusA X i N g U)=
      let O:=castObs hn (plusA X i N f (fun _=>1)*plusA X i N g (fun _=>1))
      (∫r,(gaugeDensity (P.tr.β i N) (fillInteriorFree r):ℂ)*
        LatticeGap.berezin (fillInteriorFree r) (P.tr.m i N) O ∂interiorFreeMeasure (n:=n))/
      (∫r,(gaugeDensity (P.tr.β i N) (fillInteriorFree r):ℂ)*
        vacuum (fillInteriorFree r) (P.tr.m i N) ∂interiorFreeMeasure (n:=n)):=by
  dsimp only
  unfold LatticeGap.expect
  have hO:(fun U:Config (P.tr.size i N)=>plusA X i N f U*plusA X i N g U)=
      fun _=>plusA X i N f (fun _=>1)*plusA X i N g (fun _=>1):=by
    funext U
    rw [actual_plusA_constant X i N f U (fun _=>1),actual_plusA_constant X i N g U (fun _=>1)]
  rw [hO,A_constIntegral_cast hn,A_denominator_cast hn,actual_A_interior_bare_denominator]
  rw [actual_A_interior_constObserver]
  apply castObs_invariant hn
  intro u
  rw [map_mul,actual_plusA_obsGauge,actual_plusA_obsGauge]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_interior_bare_denominator
#print axioms B7ActualOldOriginalObsGauge.actual_P_interior_bare_denominator
#print axioms B7ActualOldOriginalObsGauge.actual_A_pair_interior
#print axioms B7ActualOldOriginalObsGauge.actual_P_pair_interior
