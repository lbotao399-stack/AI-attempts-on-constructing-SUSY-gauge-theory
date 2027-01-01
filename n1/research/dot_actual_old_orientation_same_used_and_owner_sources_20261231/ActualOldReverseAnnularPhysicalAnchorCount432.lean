import OriginalActualOwnerBallCount851
import OriginalActualCenteredCellLabelCount851
import OriginalActualSelectedEnergyRoster851

/-! Actual old reverse H200-minus-H2 annular row counts.
The actual fine positive plane roster is injected by old centered
parent, literal child digit, and both physical axes; the coarse
noise and plane rosters use their own stored positive keys.
No arbitrary volume count, channel multiplicity, or path count.
Source only. -/
namespace XuGap.ActualOldReverseAnnularPhysicalAnchorCount432
open scoped BigOperators
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  ActualNativeFaceSelectorBall851 ActualCenteredCellLabelCount851
  ActualSeedOwnerCardinality851 ActualOwnerAncillaryCount851
  ActualPhysicalRowPriceBinding851 ActualOwnerEnergyBinding851
  ActualOwnerEnergyExponential851 ActualCompulsoryOwnerFinal851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][DecidableEq F][DecidableEq C]

theorem actualOldReverseAnnularAnchorInBall432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)(b:ℕ)(hb:200*r≤(b:ℝ))
    (x:NativeSite m)
    (hx:outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) x=true):
    x∈actualOwnerBallUnion sites r C0 b:=by
  classical
  have hh:(nativeFullH200Mask sites r C0 x)=true:=
    (Bool.and_eq_true_iff.mp hx).1
  have hh':∃ s,originalFullSeedOwner851 sites r s=C0 ∧ ∃ y∈sites s,dist x y≤200*r:=by
    simpa [nativeFullH200Mask,ownerH200] using hh
  obtain ⟨s,hs,y,hy,hxy⟩:=hh'
  have hd:dist y x≤(b:ℝ):=by rw [dist_comm]; exact hxy.trans hb
  change (nativeSupDist y x:ℝ)≤(b:ℝ) at hd
  have hn:nativeSupDist y x≤b:=by exact_mod_cast hd
  exact Finset.mem_biUnion.mpr ⟨s,(nativeOwnerMembership sites r C0 s).mpr hs,
    Finset.mem_biUnion.mpr ⟨y,hy,distInBall b y x hn⟩⟩

/-- Finite actual physical positive plane and bond decoding. Merely
using a projected site is not an injection for the fine row:
the true old centered child digit is indispensable. -/
theorem actualOldReverseAnnularPhysicalCounts432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (sites:Seed→Finset (NativeSite m))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)
    (hL:0<L)(hn:n=L*m)(hb:200*r≤(b:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (hFine:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)))
    (hNoise:Function.Injective X.bond)
    (hCoarse:Function.Injective (fun q:C=>(X.cx q,X.cμ q,X.cν q))):
    let out:=outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)
    let count:=Ninc*(2*b+1)^4*nativeOwnerCount sites r C0
    (rawOwned out (fun p=>nativeCenteredParent (m:=m) L (X.fx p))).card≤(L^4*16)*count ∧
    (rawOwned out (fun q=>toNativeSite (X.bond q).1)).card≤4*count ∧
    (rawOwned out (fun q=>toNativeSite (X.cx q))).card≤16*count:=by
  classical
  intro out count
  let S:=actualOwnerBallUnion sites r C0 b
  have hs:S.card≤count:=actualOwnerBallUnionCount sites r C0 b Ninc hi
  have hf {I:Type}[Fintype I](anchor:I→NativeSite m)(i:I)
      (hh:i∈rawOwned out anchor):anchor i∈S:=
    actualOldReverseAnnularAnchorInBall432 sites r C0 b hb _ (Finset.mem_filter.mp hh).2
  have hNative:Function.Injective (toNativeSite (m:=m)):=by
    intro x y he
    apply nativeCenteredDigitInjective (n:=m) (m:=m) 1 (by decide) (by simp)
    apply Prod.ext
    · simpa [nativeCenteredParent,toNativeSite] using he
    · exact Subsingleton.elim _ _
  let ff:F↪NativeSite m×((Fin 4→Fin L)×Fin 4×Fin 4):=
    ⟨fun p=>(nativeCenteredParent (m:=m) L (X.fx p),
      nativeChildOffset L hL (X.fx p),X.fμ p,X.fν p),by
      intro p q h
      apply hFine
      exact Prod.ext (nativeCenteredDigitInjective L hL hn
        (Prod.ext (congrArg Prod.fst h) (congrArg (fun v=>v.2.1) h)))
        (congrArg (fun v=>v.2.2) h)⟩
  let fb:B↪NativeSite m×Fin 4:=
    ⟨fun q=>(toNativeSite (X.bond q).1,(X.bond q).2),by
      intro p q h
      apply hNoise
      exact Prod.ext (hNative (congrArg Prod.fst h)) (congrArg Prod.snd h)⟩
  let fc:C↪NativeSite m×(Fin 4×Fin 4):=
    ⟨fun q=>(toNativeSite (X.cx q),X.cμ q,X.cν q),by
      intro p q h
      apply hCoarse
      exact Prod.ext (hNative (congrArg Prod.fst h)) (congrArg Prod.snd h)⟩
  have bound {I J:Type}[Fintype I][Fintype J](anchor:I→NativeSite m)
      (e:I↪NativeSite m×J)(he:∀v,(e v).1=anchor v):
      (rawOwned out anchor).card≤Fintype.card J*count:=by
    rw [←Finset.card_map e]
    have hsub:(rawOwned out anchor).map e⊆S.product Finset.univ:=by
      intro q hq
      obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hq
      exact Finset.mem_product.mpr ⟨by rw [he];exact hf anchor i hi,Finset.mem_univ _⟩
    calc
      _≤(S.product (Finset.univ:Finset J)).card:=Finset.card_le_card hsub
      _=S.card*Fintype.card J:=by simp
      _≤Fintype.card J*count:=by rw [mul_comm]; exact Nat.mul_le_mul_left _ hs
  refine ⟨?_,?_,?_⟩
  · simpa [Fintype.card_pi,mul_assoc] using bound
      (fun p=>nativeCenteredParent (m:=m) L (X.fx p)) ff (fun _=>rfl)
  · simpa using bound (fun q=>toNativeSite (X.bond q).1) fb (fun _=>rfl)
  · simpa using bound (fun q=>toNativeSite (X.cx q)) fc (fun _=>rfl)
end
end XuGap.ActualOldReverseAnnularPhysicalAnchorCount432
