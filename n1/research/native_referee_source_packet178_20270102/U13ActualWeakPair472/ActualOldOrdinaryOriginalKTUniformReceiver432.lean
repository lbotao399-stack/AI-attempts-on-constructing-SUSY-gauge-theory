import ActualOldOrdinaryOriginalKTMass432
import ActualOldOrdinaryOriginalCorrectedKTSplit432
import ActualOldOrdinaryOriginalColumnMass432
import ActualOldOrdinaryOriginalBandUniformMass432
import ActualOldOrdinaryOriginalCorrectorZeroPositiveMass432
/-! True same literal original corrected KT bank: all ordinary S,P,H,
zero-ζ corrector numerical masses populated from actual native
sources. Only prior actual Gin and actual grouped residual half
reserve remain. No independent absolute row callback for any of
those four primitive sources. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable

theorem actualOldOrdinaryOriginalKTUniformReceiver432(J:ℕ)(K:ℝ)(hK:0<K):
  ∃σ ηA η0 Pcap Acap:ℝ,0<σ ∧ 0<ηA ∧ 0<η0 ∧ 0<Pcap ∧ 0<Acap ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(N M:ℕ)[NeZero N][NeZero M],N=s.L*M→
      ∀(Read:Type)(Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
      (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η a:ℝ)
      (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
      (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(z:ℂ)(g:ℝ≥0∞),
      0≤a→a≤ηA/(2*(s.L:ℝ)^3)→2*a*s.L≤σ/2→0<η→η≤η0→
      actualOldOrdinaryPathMassCap432 Gin g→
      let F:=actualOldOrdinaryOriginalCompressionPairedProduct432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z 0
      let E:=actualOldOrdinaryOriginalCompressionResidual432 F s.L Vcolumn readColumn a
      actualOldOrdinaryPathMassCap432 E (2:ℝ≥0∞)⁻¹→
      let p:=ENNReal.ofReal Pcap
      let c:=ENNReal.ofReal (3*(s.L:ℝ)*Real.sqrt s.L*Real.exp (a*(4*((s.J-1:ℕ):ℝ)*s.L)))
      let b:=1+(1+p)*g*p
      let f:=1+ENNReal.ofReal ‖Complex.exp (star z/2)‖*c
      let q:=ENNReal.ofReal (Acap*(s.L:ℝ)^14)
      actualOldOrdinaryPathMassCap432
        (actualOldOrdinaryOriginalCompressionKTBank432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z)
        ((p*(f*b))*(q*2)+((1+p)*f)*(q*2)):=by
  obtain ⟨σ,η0,Pcap,hσ,hη0,hPcap,hPH⟩:=actualOldOrdinaryOriginalBandUniformMass432 J K hK
  obtain ⟨ηA,M0,Acap,hηA,hM0,hAcap,hA0⟩:=actualOldOrdinaryOriginalCorrectorZeroPositiveMass432 J
  refine ⟨σ,ηA,η0,Pcap,Acap,hσ,hηA,hη0,hPcap,hAcap,?_⟩
  intro s tail hJ hAd hm hodd N M hN hM hNM Read Vf Vcolumn Ustar cutF cutC η a readF readColumn readC Gin z g ha haA haP hη hη0' hGin
  letI:=hN
  letI:=hM
  dsimp only []
  intro hE
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) Vcolumn cutF readColumn a
  let P:=actualOldOrdinaryOriginalBandProjectionBank432 N tail Vf cutF η K readF 1 a
  let H:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) Ustar cutC η K readC s.L a
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail 0 Vcolumn cutF readColumn a
  let F:=actualOldOrdinaryOriginalCompressionPairedProduct432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z 0
  let E:=actualOldOrdinaryOriginalCompressionResidual432 F s.L Vcolumn readColumn a
  let c:=ENNReal.ofReal (3*(s.L:ℝ)*Real.sqrt s.L*Real.exp (a*(4*((s.J-1:ℕ):ℝ)*s.L)))
  let p:=ENNReal.ofReal Pcap
  let q:=ENNReal.ofReal (Acap*(s.L:ℝ)^14)
  have hL1:1≤(s.L:ℝ):=by exact_mod_cast s.hL
  have haP1:2*a*(1:ℕ)≤σ/2:=by nlinarith [mul_le_mul_of_nonneg_left hL1 (show 0≤2*a by positivity)]
  have hS:actualOldOrdinaryPathMassCap432 S c:=by
    constructor
    · intro x d;exact (actualOldOrdinaryOriginalVariableColumnMass432 N M s.L (s.J-1) Vcolumn cutF readColumn a ha s.hL hNM x (0,0) d).1
    · intro y d;exact (actualOldOrdinaryOriginalVariableColumnMass432 N M s.L (s.J-1) Vcolumn cutF readColumn a ha s.hL hNM (0,0) y d).2
  have hP:actualOldOrdinaryPathMassCap432 P p:=by
    constructor
    · intro x d;exact (hPH s tail hJ hAd hm hodd N Vf cutF readF 1 a η ha haP1 hη hη0' x d).1
    · intro x d;exact (hPH s tail hJ hAd hm hodd N Vf cutF readF 1 a η ha haP1 hη hη0' x d).2.1
  have hH:actualOldOrdinaryPathMassCap432 H p:=by
    constructor
    · intro x d;exact (hPH s tail hJ hAd hm hodd M Ustar cutC readC s.L a η ha haP hη hη0' x d).2.2.1
    · intro x d;exact (hPH s tail hJ hAd hm hodd M Ustar cutC readC s.L a η ha haP hη hη0' x d).2.2.2
  have hA:actualOldOrdinaryPathMassCap432 A q:=by
    constructor
    · intro x d;exact (hA0 s tail hJ hAd hm hodd N M hNM Read Vcolumn cutF readColumn a ha haA x d).1
    · intro x d;exact (hA0 s tail hJ hAd hm hodd N M hNM Read Vcolumn cutF readColumn a ha haA x d).2
  exact actualOldOrdinaryOriginalKTMass432 S P Gin H A E z c p g p q hS hP hGin hH hA hE
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalKTUniformReceiver432
