import Step05ActualNativeLiftedDescriptorPeriodization432
import Step05ActualNativePhysicalJetPolarPrice432

/-! True physical periodized numbered basis restrictions agree with
integer-cover labels when both labels lie in the same bounded box
strictly smaller than the period. No assumption of no alias for long
cover paths; long paths are separately controlled by the actual
exponential rooted mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem rawTopNativeLiftSiteNoAlias432(P:ℕ)(hP:2*P<n)(x z:LiftVector)
    (hx:∀j,|x j|≤(P:ℤ))(hz:∀j,|z j|≤(P:ℤ))
    (h:rawTopNativePeriodizeLiftSite432 (n:=n) x=rawTopNativePeriodizeLiftSite432 (n:=n) z):x=z:=by
  funext j
  have he:=congrArg (fun y=>actualA0OriginalNativeSiteCoord432 y j) h
  simp only [rawTopNativePeriodizeLiftSite432,actualA0OriginalNativeCoordSite432] at he
  obtain ⟨d,hd⟩:((n:ℤ)∣z j-x j):=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hAbs:|z j-x j|<(n:ℤ):=by
    have h1:=abs_le.mp (hx j)
    have h2:=abs_le.mp (hz j)
    have hP':2*(P:ℤ)<(n:ℤ):=by exact_mod_cast hP
    rw [abs_lt]
    constructor <;> linarith
  rw [hd,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤n)] at hAbs
  have hn:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd':|d|<1:=by
    by_contra! hh
    have hle:=mul_le_mul_of_nonneg_left hh hn.le
    linarith
  have hd0:d=0:=by rw [abs_lt] at hd';omega
  rw [hd0,mul_zero] at hd
  linarith

abbrev RawTopNativeLiftedJetSlot432:Type:=(LiftVector×Fin 4)×Fin 3

def rawTopNativePeriodizeLiftJet432(q:RawTopNativeLiftedJetSlot432):RawTopNativePhysicalJetSlot432 n:=
  ((rawTopNativePeriodizeLiftSite432 q.1.1,q.1.2),q.2)

theorem rawTopNativeLiftJetNoAlias432(P:ℕ)(hP:2*P<n)(q s:RawTopNativeLiftedJetSlot432)
    (hq:∀j,|q.1.1 j|≤(P:ℤ))(hs:∀j,|s.1.1 j|≤(P:ℤ)):
    rawTopNativePeriodizeLiftJet432 (n:=n) q=rawTopNativePeriodizeLiftJet432 (n:=n) s↔q=s:=by
  constructor
  · intro h
    have hsite:=rawTopNativeLiftSiteNoAlias432 P hP q.1.1 s.1.1 hq hs (congrArg (fun y=>y.1.1) h)
    have haxis:=congrArg (fun y=>y.1.2) h
    have hc:=congrArg Prod.snd h
    exact Prod.ext (Prod.ext hsite haxis) hc
  · rintro rfl;rfl

theorem rawTopNativeLiftedBasisRead432(P:ℕ)(hP:2*P<n)(q s:RawTopNativeLiftedJetSlot432)
    (hq:∀j,|q.1.1 j|≤(P:ℤ))(hs:∀j,|s.1.1 j|≤(P:ℤ)):
    rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) q)
      (rawTopNativePeriodizeLiftJet432 (n:=n) s).1 (rawTopNativePeriodizeLiftJet432 (n:=n) s).2=
      if s=q then 1 else 0:=by
  classical
  have he:((rawTopNativePeriodizeLiftJet432 (n:=n) s).1,(rawTopNativePeriodizeLiftJet432 (n:=n) s).2)=
      rawTopNativePeriodizeLiftJet432 (n:=n) s:=Prod.eta _
  by_cases h:s=q
  · subst s
    simp [rawTopNativePhysicalJetBasis432]
  · have hh:rawTopNativePeriodizeLiftJet432 (n:=n) s≠rawTopNativePeriodizeLiftJet432 (n:=n) q:=
      fun H=>h ((rawTopNativeLiftJetNoAlias432 P hP s q hs hq).mp H)
    simp [rawTopNativePhysicalJetBasis432,h,hh]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftSiteNoAlias432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedBasisRead432
