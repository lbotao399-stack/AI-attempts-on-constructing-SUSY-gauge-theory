import ActualOldSelectedConnectorCommonGauge432
import ActualOldNativeCenteredForestCore432

/-! Actual fixed patch straight-connector positive L1 incidence.
For each of the L stored positive steps, translating a lifted
patch index to a physical site is injective in admitted
nonwrapping patch width p≤n. Distinct step occurrences remain
in the sum. Physical full straight-read set used only as a
positive upper bound (one set, L times). Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldFramePatchSiteInjective432(root:Site n)(p:ℕ)(hpn:p≤n):
    Function.Injective (actualOldFramePatchSite432 root p):=by
  intro x y h
  funext i
  apply Fin.ext
  have hh:=congrArg (fun u=>actualOldNativeCoord432 u i) h
  unfold actualOldFramePatchSite432 at hh
  simp only [actualOldNativeCoordEndSigned432,canonicalRoute_net] at hh
  have heq:((actualOldFramePatchOffset432 p x i:ℤ):ZMod n)=
      ((actualOldFramePatchOffset432 p y i:ℤ):ZMod n):=add_left_cancel hh
  have hd:= (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
  have hdiv:(n:ℤ)∣((x i).val:ℤ)-((y i).val:ℤ):=by
    first | convert hd using 1 <;> simp [actualOldFramePatchOffset432] <;> ring
          | convert dvd_neg.mpr hd using 1 <;> simp [actualOldFramePatchOffset432] <;> ring
  obtain ⟨k,hk⟩:=hdiv
  have hn:0<(n:ℤ):=by exact_mod_cast NeZero.pos n
  have hx:((x i).val:ℤ)<n:=by exact_mod_cast (x i).isLt.trans_le hpn
  have hy:((y i).val:ℤ)<n:=by exact_mod_cast (y i).isLt.trans_le hpn
  have h0:0≤((x i).val:ℤ):=by positivity
  have h1:0≤((y i).val:ℤ):=by positivity
  have hk0:k=0:=by
    by_contra h'
    rcases lt_or_gt_of_ne h' with hneg|hpos
    · have hh: k≤-1:=by omega
      nlinarith [mul_le_mul_of_nonneg_left hh hn.le]
    · have hh:1≤k:=by omega
      nlinarith [mul_le_mul_of_nonneg_left hh hn.le]
  rw [hk0,mul_zero] at hk
  omega

def actualOldStraightPatchRead432(root:Site n)(p:ℕ)(i:Fin 4)(k:ℕ)
    (x:ActualOldFramePatchIndex432 p):Link n:=
  (endSigned (actualOldFramePatchSite432 root p x) (List.replicate k (.inl i)),i)

theorem actualOldStraightShiftInjective432(i:Fin 4)(k:ℕ):
    Function.Injective (fun x:Site n=>endSigned x (List.replicate k (.inl i))):=by
  intro x y h
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 x j=actualOldNativeCoord432 y j
  have hh:=congrArg (fun u=>actualOldNativeCoord432 u j) h
  simp only [actualOldNativeCoordEndSigned432] at hh
  exact add_right_cancel hh

theorem actualOldStraightPatchReadInjective432(root:Site n)(p:ℕ)(hpn:p≤n)(i:Fin 4)(k:ℕ):
    Function.Injective (actualOldStraightPatchRead432 root p i k):=by
  intro x y h
  apply actualOldFramePatchSiteInjective432 root p hpn
  exact actualOldStraightShiftInjective432 i k (congrArg Prod.fst h)

def actualOldStraightPatchReadSet432(root:Site n)(p L:ℕ)(i:Fin 4):Finset (Link n):=
  Finset.univ.biUnion (fun k:Fin L=>
    Finset.univ.image (actualOldStraightPatchRead432 root p i k.val))

theorem actualOldStraightPathChordSum432(U:Config n)(x:Site n)(i:Fin 4)(L:ℕ):
    chord (signedTransport U x (List.replicate L (.inl i)))≤
      ∑k:Fin L,chord (U (endSigned x (List.replicate k.val (.inl i)),i)):=by
  induction L generalizing x with
  | zero=>simp [signedTransport,chord]
  | succ L ih=>
    rw [List.replicate_succ,signedTransport,Fin.sum_univ_succ]
    have h:=nativeChordMul (U (x,i)) (signedTransport U (advance x i) (List.replicate L (.inl i)))
    refine h.trans ?_
    have hh:=ih (advance x i)
    simpa [stepUnit,stepEnd,endSigned,List.replicate_succ] using add_le_add_left hh (chord (U (x,i)))

theorem actualOldStraightPatchChordIncidence432(U:Config n)(root:Site n)
    (p L:ℕ)(hpn:p≤n)(i:Fin 4):
    (∑x:ActualOldFramePatchIndex432 p,
      chord (signedTransport U (actualOldFramePatchSite432 root p x)
        (List.replicate L (.inl i))))≤
      (L:ℝ)*∑e∈actualOldStraightPatchReadSet432 root p L i,chord (U e):=by
  classical
  calc
    _≤∑x:ActualOldFramePatchIndex432 p,∑k:Fin L,
      chord (U (actualOldStraightPatchRead432 root p i k.val x)):=by
      exact Finset.sum_le_sum (fun x _=>actualOldStraightPathChordSum432 U _ i L)
    _=∑k:Fin L,∑x:ActualOldFramePatchIndex432 p,
      chord (U (actualOldStraightPatchRead432 root p i k.val x)):=Finset.sum_comm
    _≤∑_k:Fin L,∑e∈actualOldStraightPatchReadSet432 root p L i,chord (U e):=by
      apply Finset.sum_le_sum
      intro k _
      rw [←Finset.sum_image]
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,he⟩
        · intro e _ _
          exact Real.sqrt_nonneg _
      · exact fun _ _ _ _ h=>actualOldStraightPatchReadInjective432 root p hpn i k.val h
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul]

end Step17Source.Occupied.Marked
