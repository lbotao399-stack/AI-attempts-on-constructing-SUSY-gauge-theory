import ActualProtectedRadialRawSiteGuardJan02
import ActualOldNativeRawBondPassFromPathChord432
import ActualOldNativeRawSuccessfulBondCompleteReadLocal432

/-! Original actual raw bond success on the protected radial
segment, from the literal successful-branch complete read list.
The exact native donor compares the true transformed connectors
using genuine rooted-frame minimizers and true J-fold normalized
means. No new fit, tag or global weak field. The shared native
raw geometry must be staged once as in shared_raw_rebind_overlay.
Native coimport replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Ug"=>actualOldLocalGaugeField432 g U

/-- Actual all complete physical root/pair and sampled straight
reads are controlled by D in one fixed local frame. H is the
genuine original site-table integer lift cap and K>=max(8H,L).
The strict physical donor gives actual branch success and
a bound on the SAME normalized Q, not an auxiliary predictor. -/
theorem actualNativeRawBondPassFromCompleteLocalReadJan02(hδQ:δQ≤1)
    (e:Link M.val)(H K:ℕ)(D:ℝ)(hD:0≤D)
    (hLift:∀i j,(T.lift i j).natAbs≤H)(hKH:8*H≤K)(hKL:step.L≤K)
    (hsmall:3*(K:ℝ)*D<1)(hpass:3*(K:ℝ)*D<δF)
    (hBond:(25*(K:ℝ)*D)^2/2<δQ)
    (hRead:∀f∈actualOldNativeRawGoodBondReads432 G e,chord (Ug f)≤D):
    rawSiteOK432 G U e.1 ∧ rawSiteOK432 G U (advance e.1 e.2) ∧
      rawBondOK432 G U a e ∧
      chord (g (fineCenter step.L step.hL hNM e.1)*rawPredictor432 G U a b hδQ e*
        (g (fineCenter step.L step.hL hNM (advance e.1 e.2)))⁻¹)≤50*(K:ℝ)*D:=by
  classical
  have hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K:=by
    intro i j o
    rw [actualProtectedOrderedRouteLengthJan02]
    calc
      _≤∑c:Fin 4,2*H:=by
        apply Finset.sum_le_sum
        intro c _
        change (T.lift j c-T.lift i c).natAbs≤2*H
        have hsub:(T.lift j c-T.lift i c).natAbs≤
            (T.lift j c).natAbs+(T.lift i c).natAbs:=by
          simpa [sub_eq_add_neg,Int.natAbs_neg] using
            Int.natAbs_add_le (T.lift j c) (-(T.lift i c))
        exact hsub.trans (by simpa [two_mul] using Nat.add_le_add (hLift j c) (hLift i c))
      _=8*H:=by simp;ring
      _≤K:=hKH
  have hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K:=by
    intro i o
    rw [actualProtectedOrderedRouteLengthJan02]
    calc
      _≤∑j:Fin 4,H:=Finset.sum_le_sum fun j _=>hLift i j
      _=4*H:=by simp
      _≤K:=by omega
  have hPRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),chord (Ug f)≤D:=by
    intro y hy i j o f hf
    exact hRead f (actualOldNativeRawGoodBondPairReads432 G e y (by simpa using hy) i j o f hf)
  have hRRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),chord (Ug f)≤D:=by
    intro y hy i o f hf
    apply hRead
    unfold actualOldNativeRawGoodBondReads432
    apply Finset.mem_union_left
    have hm:=actualOldNativeRawRootReadMem432 G y i o f hf
    have hey:y=e.1∨y=advance e.1 e.2:=by simpa using hy
    rcases hey with rfl|rfl
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ hm
  have hSRead:∀j:TagB,∀f∈actualRouteReads ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate step.L (.inl e.2)),chord (Ug f)≤D:=by
    intro j f hf
    exact hRead f (actualOldNativeRawGoodBondLineReads432 G e j f hf)
  let ε:ℝ:=(K:ℝ)*D
  have hε:0≤ε:=by dsimp [ε]; positivity
  have hpair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,
      chord (rawPair432 G Ug y i j o)≤ε:=by
    intro y hy i j o
    unfold rawPair432
    exact (actualOldLocalWeakRouteChord432 Ug _ _ D hD (hPRead y hy i j o)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hPLen i j o) hD)
  have hroot:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,
      chord (rawRoot432 G Ug y i o)≤ε:=by
    intro y hy i o
    unfold rawRoot432
    exact (actualOldLocalWeakRouteChord432 Ug _ _ D hD (hRRead y hy i o)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hRLen i o) hD)
  have hline:∀j:TagB,chord (signedTransport Ug ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate step.L (.inl e.2)))≤ε:=by
    intro j
    exact (actualOldLocalWeakRouteChord432 Ug _ _ D hD (hSRead j)).trans
      (mul_le_mul_of_nonneg_right (by simpa using (show (step.L:ℝ)≤K by exact_mod_cast hKL)) hD)
  have hSite:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),rawSiteOK432 G U y:=by
    intro y hy
    exact (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn g U y).1
      (actualOldRawSitePassWeakPaths432 G Ug y ε (by simpa [ε,mul_assoc] using hpass)
        (hpair y hy) (hroot y hy))
  have hB:=actualOldNativeOriginalRawBondPassFromPathChord432 (hNM:=hNM) T
    axialDecode member decode δF δQ Cn g U a hδQ e ε hε
    (by simpa [ε,mul_assoc] using hsmall) (by simpa [ε,mul_assoc] using hpass)
    hpair hroot hline (by simpa [ε,mul_assoc] using hBond)
  have hQ:=actualOldNativeOriginalRawTransformedQChord432 (hNM:=hNM) T
    axialDecode member decode δF δQ Cn g U a b hδQ e K D hD hsmall hpass hKL
    hPLen hRLen hPRead hRRead hSRead
  exact ⟨hSite e.1 (by simp),hSite (advance e.1 e.2) (by simp),hB,hQ⟩

end
end Step17Source.Occupied.Marked
