import B7ActualMarkedHeightIntegral432
import OriginalActualPhysicalChiralBlockMassSplit432
import OriginalGroupedPointwiseBinding851

namespace ActualU08RosterHeightCap432
open scoped BigOperators Matrix
open Matrix Equiv MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge U08Rect OriginalActualPairedGram432
noncomputable section
variable {Ω:Type*}[MeasurableSpace Ω]{n:ℕ}[NeZero n]{k r:ℕ}{σ:Type*}[DecidableEq σ]

def actualPickedGramMoment (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ)
    (e:PIndex r≃Fin (r*2))(w:Fin k→ℝ)(L:Finset (Fin (r*2))):ℝ :=
  actualSelectedPhysicalGram (physicalSpectralRows (pickedSpectralMatrix R m S rows ω t) e) w L

def actualPickedComplementTerm (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ)
    (e:PIndex r≃Fin (r*2))(L:Finset (Fin (r*2))):ℝ :=
  (gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re) *
  (Real.sqrt (actualPickedGramMoment R m S rows ω t e (fun j=>‖S.weight ω j‖) L) *
   Real.sqrt (actualPickedGramMoment R m S rows ω t e (fun j=>‖S.weight ω j‖) (Finset.univ\L)))

omit [NeZero n] [DecidableEq σ] in
theorem actualMassCompensatedFourProduct (p a b u v x y m K T P:ℝ)(r:ℕ)
    (hp:0≤p)(ha:0≤a)(hb:0≤b)(hu:0≤u)(_hv:0≤v)(hx:0≤x)(hy:0≤y)
    (_hm:0 < m)(hK:0≤K)(hT:0≤T)(hP:0≤P)
    (h1:a^2≤u*x)(h2:b^2≤v*y)
    (hrow:u*v≤(K*T)^4*m^(2*r))
    (hmass:p^4*m^(2*r)*x*y=P):
    p*(Real.sqrt a*Real.sqrt b) ≤ K*T*root4 P :=by
  have hs:(p*(Real.sqrt a*Real.sqrt b))^4=p^4*a^2*b^2:=by
    rw [mul_pow,mul_pow,show (Real.sqrt a)^4=((Real.sqrt a)^2)^2 by ring,
      show (Real.sqrt b)^4=((Real.sqrt b)^2)^2 by ring,Real.sq_sqrt ha,Real.sq_sqrt hb]
    ring
  have ht:(root4 P)^4=P:=by
    unfold root4
    rw [show (Real.sqrt (Real.sqrt P))^4=((Real.sqrt (Real.sqrt P))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hP]
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold root4; positivity) (show (4:ℕ)≠0 by decide)).mp
  rw [hs,mul_pow,ht]
  calc
    _=p^4*(a^2*b^2):=by ring
    _≤p^4*((u*x)*(v*y)):=mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hu hx)) (by positivity)
    _=p^4*(u*v)*x*y:=by ring
    _≤p^4*((K*T)^4*m^(2*r))*x*y:=by gcongr
    _=(K*T)^4*P:=by rw [←hmass]; ring

omit [DecidableEq σ] in
/-- The compensated mass cancellation for one literal complementary term
of the original signed marked density. The physical row bound and
literal four-source mass product are the named inputs; there is no
division by an individual vanishing source or vacuum. -/
theorem actualPickedComplementMassCap (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ)
    (e:PIndex r≃Fin (r*2))(L:Finset (Fin (r*2)))(K τ:ℝ)
    (hm:0 < m)(hK:0≤K)
    (hp:0≤gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re)
    (hP:∀ j,0≤historyPairedDensity R β m j ω)
    (hrow:actualPickedGramMoment R m S rows ω t e (fun _=>1) L *
      actualPickedGramMoment R m S rows ω t e (fun _=>1) (Finset.univ\L) ≤
      (K*Real.exp (τ*(r:ℝ)/2))^4*m^(2*r))
    (hmass:(gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re)^4*m^(2*r)*
      actualPickedGramMoment R m S rows ω t e (fun j=>‖S.weight ω j‖^2) L *
      actualPickedGramMoment R m S rows ω t e (fun j=>‖S.weight ω j‖^2) (Finset.univ\L) =
      historyPairedDensity R β m 0 ω*historyPairedDensity R β m 1 ω*
      historyPairedDensity R β m 2 ω*historyPairedDensity R β m 3 ω):
    actualPickedComplementTerm R β m S rows ω t e L ≤ K*Real.exp (τ*(r:ℝ)/2)*
      root4 (historyPairedDensity R β m 0 ω*historyPairedDensity R β m 1 ω*
      historyPairedDensity R β m 2 ω*historyPairedDensity R β m 3 ω):=by
  let U:=physicalSpectralRows (pickedSpectralMatrix R m S rows ω t) e
  let w:Fin k→ℝ:=fun j=>‖S.weight ω j‖
  have hn:∀ j,0≤w j:=fun _=>norm_nonneg _
  unfold actualPickedComplementTerm
  refine actualMassCompensatedFourProduct _ _ _ _ _ _ _ m K _ _ r hp
    (actualSelectedPhysicalGram_nonneg U w hn L)
    (actualSelectedPhysicalGram_nonneg U w hn _)
    (actualSelectedPhysicalGram_nonneg U (fun _=>1) (fun _=>zero_le_one) L)
    (actualSelectedPhysicalGram_nonneg U (fun _=>1) (fun _=>zero_le_one) _)
    (actualSelectedPhysicalGram_nonneg U (fun j=>w j^2) (fun _=>sq_nonneg _) L)
    (actualSelectedPhysicalGram_nonneg U (fun j=>w j^2) (fun _=>sq_nonneg _) _)
    hm hK (Real.exp_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (hP 0) (hP 1)) (hP 2)) (hP 3))
    (actualSelectedPhysicalGram_interpol U w L)
    (actualSelectedPhysicalGram_interpol U w _) hrow hmass

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualMassCompensatedFourProduct
#print axioms ActualU08RosterHeightCap432.actualPickedComplementMassCap
