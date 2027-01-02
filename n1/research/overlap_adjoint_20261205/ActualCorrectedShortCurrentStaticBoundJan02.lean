import ActualCorrectedShortAffineGermJan02
import ActualMandatoryAffineReplayJan02
import ActualCorrectedDefaultRareArgsJan02
import Mathlib.Tactic

/-! Exact nonzero-profile control of the actual affine current
on a fixed A_sigma. Inactive RAW L need not vanish: physical
coordinates outside the active window embedding are zero.
Frozen contribution stays in fAN. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualChosenSeedSector851
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

private theorem actualListProductNonzeroAtJan02 {I:Type}(f:I→ℝ)
    (l:List I)(h:(l.map f).prod≠0)(i:I)(hi:i∈l):f i≠0:=by
  induction l with
  | nil=>simp at hi
  | cons a t ih=>
    simp only [List.map_cons,List.prod_cons,mul_ne_zero_iff] at h
    rcases List.mem_cons.mp hi with rfl|ht
    · exact h.1
    · exact ih h.2 ht

variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "H" =>ActualFirstSignedChannel432
local notation "F" =>RegisteredFace N.val
local notation "B" =>RegisteredBond M.val
local notation "C" =>RegisteredFace M.val
local notation "K" =>RegisteredComplement M.val
local notation "RR" =>ActualOldAllChannelInputRow432 N M
local notation "Col" =>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (Dcopy:H→ActualSixPhysicalRows851.Rows F B C K)
variable (selected:H→InputRow F B→Bool)(localRows:Finset RR)
local notation "Ran" =>actualCorrectedShortAffineRowsJan02 A Dcopy selected localRows
local notation "a" z q=>actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z q
local notation "rad" z e=>actualCorrectedShortAffineRadiusJan02 A Dcopy selected localRows z e

theorem actualShortAffineCoordinateLeRadiusJan02(z:A.used→ℝ)(q:Col):
    |a z q|≤rad z q.1:=by
  have hq:(a z q)^2≤∑c:Fin 3,(a z (q.1,c))^2:=by
    exact Finset.single_le_sum (fun c _=>sq_nonneg (a z (q.1,c))) (Finset.mem_univ q.2)
  have hn:0≤∑c:Fin 3,(a z (q.1,c))^2:=Finset.sum_nonneg fun c _=>sq_nonneg _
  unfold actualCorrectedShortAffineRadiusJan02
  exact abs_le_of_sq_le_sq (hq.trans_eq (Real.sq_sqrt hn).symm) (Real.sqrt_nonneg _)

private theorem actualListProfileProductRangeJan02 {I:Type}(f:I→ℝ)
    (l:List I)(h:∀i,0≤f i∧f i≤1):0≤(l.map f).prod∧(l.map f).prod≤1:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg (h a).1 ih.1,(mul_le_mul (h a).2 ih.2 ih.1 (by norm_num)).trans_eq (by norm_num)⟩

theorem actualShortAffineOuterRangeJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hχ:∀x,0≤χ x∧χ x≤1):
    0≤actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows V g χ R active Cargs Fargs z∧
    actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows V g χ R active Cargs Fargs z≤1:=by
  unfold actualCorrectedShortAffineProfileJan02
  have hC:=actualListProfileProductRangeJan02
    (fun e=>smallProfile χ R (actualCorrectedAxialRadiusJan02 V g e)) Cargs (fun _=>hχ _)
  have hF:=actualListProfileProductRangeJan02
    (fun e=>smallProfile χ R (if active e then rad z e else 0)) Fargs (fun _=>hχ _)
  exact ⟨mul_nonneg hC.1 hF.1,(mul_le_mul hC.2 hF.2 hF.1 (by norm_num)).trans_eq (by norm_num)⟩

theorem actualShortAffineOuterRadiusBoundJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hR:0<R)(hcut:∀x,4≤x→χ x=0)
    (hout:actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows V g χ R active Cargs Fargs z≠0)
    (e:Link N.val)(he:e∈Fargs)(hact:active e=true):
    rad z e≤2*R:=by
  unfold actualCorrectedShortAffineProfileJan02 at hout
  have hf:((Fargs.map fun e=>smallProfile χ R (if active e then rad z e else 0)).prod)≠0:=
    (mul_ne_zero_iff.mp hout).2
  have hn:=actualListProductNonzeroAtJan02
    (fun e=>smallProfile χ R (if active e then rad z e else 0)) Fargs hf e he
  simp [hact] at hn
  exact actualSmallProfileUpper χ R (rad z e) hR hcut hn

theorem actualShortAffineCoordinateOutsideJan02(z:A.used→ℝ)(q:Col)
    (h:¬∃i:I,A.w.loc i=q):a z q=0:=by
  unfold actualCorrectedShortAffineCoordinateJan02
  simp [actualHeldCoordinate,h]

/-- Actual selected affine current bound. The two possible
zero contributors are different: L=0 outside true row support,
or a=0 outside actual physical window embedding. -/
theorem actualShortAffineCurrentOuterBoundJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(h:H)(p:InputRow F B)
    (hR:0<R)(hcut:∀x,4≤x→χ x=0)
    (hout:actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows V g χ R active Cargs Fargs z≠0)
    (hcover:∀q:Col,Ran.L (h,p) q≠0→(∃i:I,A.w.loc i=q)→q.1∈Fargs∧active q.1=true):
    |actualCorrectedShortAffineCurrentJan02 A Dcopy selected localRows z h p|
      ≤ |Ran.f (h,p)| + (2*R)*∑q:Col,|Ran.L (h,p) q|:=by
  have hterm:∀q:Col,|Ran.L (h,p) q*a z q|≤(2*R)*|Ran.L (h,p) q|:=by
    intro q
    by_cases hL:Ran.L (h,p) q=0
    · simp [hL]
    by_cases hloc:∃i:I,A.w.loc i=q
    · obtain ⟨he,hact⟩:=hcover q hL hloc
      have ha:|a z q|≤2*R:=(actualShortAffineCoordinateLeRadiusJan02 A Dcopy selected localRows z q).trans
        (actualShortAffineOuterRadiusBoundJan02 A Dcopy selected localRows V g χ R active Cargs Fargs z hR hcut hout q.1 he hact)
      rw [abs_mul,mul_comm (2*R)]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    · rw [actualShortAffineCoordinateOutsideJan02 A Dcopy selected localRows z q hloc,mul_zero,abs_zero]
      positivity
  unfold actualCorrectedShortAffineCurrentJan02
  calc
    _≤|∑q:Col,Ran.L (h,p) q*a z q|+|Ran.f (h,p)|:=abs_add_le _ _
    _≤(∑q:Col,(2*R)*|Ran.L (h,p) q|)+|Ran.f (h,p)|:=by
      apply add_le_add_right
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _=>hterm q)
    _=_:=by rw [Finset.mul_sum];ring

end Step17Source.Occupied.Marked
