import ActualFirstHardTwoOwnerInput432
import OriginalActualGeneratedAffineSource851
import OriginalActualOwnerDelayedTaylorAbsorption851
import OriginalActualAnnularOwnerReserve851

/-! Actual first compound selected affine mask and annular numerical
owner price. The original native affine formulas use sqrt channel
weight ONCE. First physical fine vertices must use the actual
hard-two→MID→centered ordinary parent, not naive even stride. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.ActualAnnularOwnerReserve851 XuGap.ActualOwnerEnergyBinding851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualNativeOwnerRawReserve851
open scoped BigOperators
variable (N M : ℕ+) (L : ℕ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed Row : Type} [Fintype Seed]

/-- Exactly original (10.15) selected mask, but on compound fine
physical links and actual first parent. A tree link is not active.
Frozen link test keeps both endpoints and all chosen seed sites. -/
def actualCompoundFrozenLink (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool) (e:FineLink N):Bool:=by
  classical exact decide (tree e=false ∧ ∃s:Seed,∃y∈sites s,
    dist (compoundNativeParent N M L cutN e.1) y≤10*r ∨
    dist (compoundNativeParent N M L cutN (e.1+Paper.unitStep e.2)) y≤10*r)

def actualCompoundActiveLink (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool) (e:FineLink N):Bool:=
  !tree e && !actualCompoundFrozenLink N M L sites cutN r tree e

def actualCompoundSelectedRow (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool)
    (potential:Row→Finset (FineLink N)) (p:Row):Bool:=by
  classical exact decide (∃e∈potential p,actualCompoundActiveLink N M L sites cutN r tree e=true)

theorem actualCompoundActiveFar (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool) (e:FineLink N)
    (h:actualCompoundActiveLink N M L sites cutN r tree e=true)
    (s:Seed) (y:NativeSite M.val) (hy:y∈sites s):
    10*r<dist (compoundNativeParent N M L cutN e.1) y :=by
  classical
  change (!tree e && !actualCompoundFrozenLink N M L sites cutN r tree e)=true at h
  simp only [Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false] at h
  obtain ⟨htree,hf⟩:=h
  by_contra! hclose
  have hn:actualCompoundFrozenLink N M L sites cutN r tree e=true:=by
    simp only [actualCompoundFrozenLink,decide_eq_true_eq]
    exact ⟨htree,s,y,hy,Or.inl hclose⟩
  rw [hf] at hn
  contradiction

theorem actualCompoundSelectedNoInner (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r b:ℝ) (hb:2*r≤10*r-b)
    (tree:FineLink N→Bool) (potential:Row→Finset (FineLink N))
    (anchor:Row→NativeSite M.val)
    (hPotential:∀ p e,e∈potential p→dist (anchor p) (compoundNativeParent N M L cutN e.1)≤b)
    (C:originalFullSeedComponent851 sites r) (p:Row)
    (hI:actualInnerUnionMask sites r C (anchor p)=true):
    actualCompoundSelectedRow N M L sites cutN r tree potential p=false:=by
  classical
  by_contra h
  have hs:actualCompoundSelectedRow N M L sites cutN r tree potential p=true:=by simpa using h
  obtain ⟨e,he,ha⟩: (∃e∈potential p,actualCompoundActiveLink N M L sites cutN r tree e=true):=
    by simpa [actualCompoundSelectedRow] using hs
  obtain ⟨A,_,hA⟩:=(actualInnerUnionMem sites r C _).mp hI
  obtain ⟨s,_,y,hy,hdy⟩:=(actualInnerMaskMem sites r A _).mp hA
  have hf:=actualCompoundActiveFar N M L sites cutN r tree e ha s y hy
  have htri:=dist_triangle (compoundNativeParent N M L cutN e.1) (anchor p) y
  linarith [hPotential p e he,dist_comm (compoundNativeParent N M L cutN e.1) (anchor p)]

variable {Y F B C K H : Type}
 [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype H]
 [DecidableEq F] [DecidableEq C]
variable {nf nc:ℕ} [NeZero nf] [NeZero nc]

/-- Exact annular hAnn aggregate from the native per-channel
Cor10.4 lower bound. Raw weights multiply only raw channel.
The negative affine coordinates already carry sqrt(w), so
actualWeightedAffineSum gives -w times the two affine sums.
Do NOT multiply them by w again. -/
theorem actualWeightedAnnularOwner
    (own:Y→Bool) (X:H→Input (n:=nf) (m:=nc) (F:=F) (B:=B) (C:=C) (K:=K))
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)
    (w:H→ℝ)(sf:H→F→Bool)(sb:H→B→Bool)
    (af:H→F→Fin 2→Fin 3→ℝ)(ab:H→B→Fin 3→ℝ)
    (Lh:H→ℝ)(hw:∀h,0≤w h)
    (hAnn:∀h,-Lh h≤rawOwner (X h) (rawOwned own (fine h))
      (rawOwned own (noise h)) (rawOwned own (coarse h)) (rawOwned own (compl h))-
        fineAffineSub (rawOwned own (fine h)) (af h) (sf h)-
        noiseAffineSub (rawOwned own (noise h)) (ab h) (sb h)):
    -(∑h,w h*Lh h)≤
      ∑h,(w h*rawOwnedEnergy own (fine h) (noise h) (coarse h) (compl h) (X h).eval+
        negativeAffine own (physicalAffineAnchor (fine h) (noise h))
          (physicalAffineSelected (sf h) (sb h)) (weightedPhysicalAffine (w h) (af h) (ab h))) :=by
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro h _
  rw [actualRawOwnedNative,actualWeightedAffineSum own (fine h) (noise h)
    (sf h) (sb h) (af h) (ab h) (w h) (hw h)]
  have hh:=mul_le_mul_of_nonneg_left (hAnn h) (hw h)
  linarith only [hh]

/-- If every native channel annular/affine loss is at most L0,
the total weighted loss is at most L0 with one normalized
channel-weight sum. -/
theorem actualWeightedAnnularCommon (w Lh:H→ℝ) (L0:ℝ)
    (hw:∀h,0≤w h)(hs:∑h,w h=1)(hL:∀h,Lh h≤L0):
    ∑h,w h*Lh h≤L0 :=by
  calc
    _≤∑h,w h*L0:=Finset.sum_le_sum (fun h _=>mul_le_mul_of_nonneg_left (hL h) (hw h))
    _=L0:=by rw [←Finset.sum_mul,hs,one_mul]

#print axioms actualCompoundActiveFar
#print axioms actualCompoundSelectedNoInner
#print axioms actualWeightedAnnularOwner
#print axioms actualWeightedAnnularCommon
end Step17Source.Occupied.HardTwo
