import ActualOldReverseAnnularPhysicalAnchorCount432
import ActualOldReverseSignedChartOwnerGeometry432

/-! Physical old signed chart annular count. True original oriented
initial-site map is a bijection in each fixed H channel; the same
two chart axes in that channel distinguish faces. Lower positive
base/chord separately decoded, no chart-anchor misownership.
Source-only. -/
namespace XuGap.ActualOldReverseSignedAnnularPhysicalAnchorCount432
open scoped BigOperators
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  ActualNativeFaceSelectorBall851 ActualCenteredCellLabelCount851
  ActualSeedOwnerCardinality851 ActualOwnerAncillaryCount851
  ActualPhysicalRowPriceBinding851 ActualOwnerEnergyBinding851
  ActualOwnerEnergyExponential851 ActualCompulsoryOwnerFinal851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open ActualOldReverseAnnularPhysicalAnchorCount432
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed F B C K:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][DecidableEq F][DecidableEq C]

/-- Finite actual physical positive plane and bond decoding. Merely
using a projected site is not an injection for the fine row:
the true old centered child digit is indispensable. -/
theorem actualOldReverseSignedAnnularPhysicalCounts432
    (X:Input (n:=N.val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)
    (hL:0<L)(hn:N.val=L*M.val)(hb:200*r≤(b:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (hFine:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)))
    (hNoise:Function.Injective X.bond)
    (hCoarse:Function.Injective (fun q:C=>(X.cx q,X.cμ q,X.cν q))):
    let out:=outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)
    let count:=Ninc*(2*b+1)^4*nativeOwnerCount sites r C0
    (rawOwned out (fun p=>nativeCenteredParent (m:=M.val) L (actualOldSignedNativeOrientedStart432 cutF h (X.fx p)))).card≤(L^4*16)*count ∧
    (rawOwned out (fun q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h (X.bond q).1))).card≤4*count ∧
    (rawOwned out (fun q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h (X.cx q)))).card≤16*count:=by
  classical
  intro out count
  let S:=actualOwnerBallUnion sites r C0 b
  have hs:S.card≤count:=actualOwnerBallUnionCount sites r C0 b Ninc hi
  have hf {I:Type}[Fintype I](anchor:I→NativeSite M.val)(i:I)
      (hh:i∈rawOwned out anchor):anchor i∈S:=
    actualOldReverseAnnularAnchorInBall432 sites r C0 b hb _ (Finset.mem_filter.mp hh).2
  have hNative:Function.Injective (toNativeSite (m:=M.val)):=by
    intro x y he
    apply nativeCenteredDigitInjective (n:=M.val) (m:=M.val) 1 (by decide) (by simp)
    apply Prod.ext
    · simpa [nativeCenteredParent,toNativeSite] using he
    · exact Subsingleton.elim _ _
  let ff:F↪NativeSite M.val×((Fin 4→Fin L)×Fin 4×Fin 4):=
    ⟨fun p=>(nativeCenteredParent (m:=M.val) L (actualOldSignedNativeOrientedStart432 cutF h (X.fx p)),
      nativeChildOffset L hL (actualOldSignedNativeOrientedStart432 cutF h (X.fx p)),X.fμ p,X.fν p),by
      intro p q he
      apply hFine
      exact Prod.ext ((actualOldSignedNativeOrientedStartEquiv432 cutF h).injective
        (nativeCenteredDigitInjective L hL hn
          (Prod.ext (congrArg Prod.fst he) (congrArg (fun v=>v.2.1) he))))
        (congrArg (fun v=>v.2.2) he)⟩
  let fb:B↪NativeSite M.val×Fin 4:=
    ⟨fun q=>(toNativeSite (actualOldSignedNativeOrientedStart432 cutC h (X.bond q).1),(X.bond q).2),by
      intro p q he
      apply hNoise
      exact Prod.ext ((actualOldSignedNativeOrientedStartEquiv432 cutC h).injective
        (hNative (congrArg Prod.fst he))) (congrArg Prod.snd he)⟩
  let fc:C↪NativeSite M.val×(Fin 4×Fin 4):=
    ⟨fun q=>(toNativeSite (actualOldSignedNativeOrientedStart432 cutC h (X.cx q)),X.cμ q,X.cν q),by
      intro p q he
      apply hCoarse
      exact Prod.ext ((actualOldSignedNativeOrientedStartEquiv432 cutC h).injective
        (hNative (congrArg Prod.fst he))) (congrArg Prod.snd he)⟩
  have bound {I J:Type}[Fintype I][Fintype J](anchor:I→NativeSite M.val)
      (e:I↪NativeSite M.val×J)(he:∀v,(e v).1=anchor v):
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
      (fun p=>nativeCenteredParent (m:=M.val) L (actualOldSignedNativeOrientedStart432 cutF h (X.fx p))) ff (fun _=>rfl)
  · simpa using bound (fun q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h (X.bond q).1)) fb (fun _=>rfl)
  · simpa using bound (fun q=>toNativeSite (actualOldSignedNativeOrientedStart432 cutC h (X.cx q))) fc (fun _=>rfl)
end
end XuGap.ActualOldReverseSignedAnnularPhysicalAnchorCount432
