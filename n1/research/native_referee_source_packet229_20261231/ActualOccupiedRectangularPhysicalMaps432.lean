import ActualOccupiedSmoothAuxiliaryColumn432
import OriginalActualCompressionGramPaths851

/-! Literal original Rectangular (1),(3),(6) maps from the actual
smooth physical column, with author plus/minus index carriers.
The complex wave scales BOTH upper and lower continued columns
rather than conjugating wave on the hole branch. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualCompressionGramPaths851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}

abbrev ActualFinePlus (N:ℕ+):={i:Slot N // ((slotEquiv N).symm i).2.1.val<2}
abbrev ActualCoarseMinus (M:ℕ+):={i:Slot M // 2≤((slotEquiv M).symm i).2.1.val}
abbrev ActualCompressionCodomain (N M:ℕ+):=ActualFinePlus N⊕ActualCoarseMinus M

/-- Actual real physical fine-to-coarse column transposed only after
forming the wave multiplier. Source Sdag is coarse->fine. -/
def actualPhysicalAF (Sdag:Matrix (Slot N) (Slot M) ℂ)(z:ℂ):
    Matrix (ActualCompressionCodomain N M) (Slot N) ℂ:=
  fun i j=>match i with
  | .inl p=>if p.val=j then 1 else 0
  | .inr q=>Complex.exp (z/2)*Sdag j q.val

def actualPhysicalAG (Sdag:Matrix (Slot N) (Slot M) ℂ)(z:ℂ):
    Matrix (ActualCompressionCodomain N M) (Slot M) ℂ:=
  fun i j=>match i with
  | .inl p=>Complex.exp (z/2)*Sdag p.val j
  | .inr q=>if q.val=j then 1 else 0

def actualAuthorColumnPaths (S:PathMatrix (Paper.Component N) (Paper.Component M)):
    PathMatrix (Slot N) (Slot M) where
  Path i j:=S.Path ((slotEquiv N).symm i) ((slotEquiv M).symm j)
  finite i j:=S.finite _ _
  coef i j:=S.coef _ _
  weight i j:=S.weight _ _
  weight_nonneg i j:=S.weight_nonneg _ _

def actualPhysicalAFPaths (S:PathMatrix (Slot N) (Slot M))(z:ℂ):
    PathMatrix (ActualCompressionCodomain N M) (Slot N) where
  Path i j:=match i with
    | .inl p=>Unit
    | .inr q=>S.Path j q.val
  finite i j:=by cases i with
    | inl p=>infer_instance
    | inr q=>exact S.finite j q.val
  coef i j:=match i with
    | .inl p=>fun _=>if p.val=j then 1 else 0
    | .inr q=>fun path=>Complex.exp (z/2)*S.coef j q.val path
  weight i j:=match i with
    | .inl _=>fun _=>1
    | .inr q=>S.weight j q.val
  weight_nonneg i j p:=by cases i with
    | inl q=>norm_num
    | inr q=>exact S.weight_nonneg j q.val p

def actualPhysicalAGPaths (S:PathMatrix (Slot N) (Slot M))(z:ℂ):
    PathMatrix (ActualCompressionCodomain N M) (Slot M) where
  Path i j:=match i with
    | .inl p=>S.Path p.val j
    | .inr q=>Unit
  finite i j:=by cases i with
    | inl p=>exact S.finite p.val j
    | inr q=>infer_instance
  coef i j:=match i with
    | .inl p=>fun path=>Complex.exp (z/2)*S.coef p.val j path
    | .inr q=>fun _=>if q.val=j then 1 else 0
  weight i j:=match i with
    | .inl p=>S.weight p.val j
    | .inr _=>fun _=>1
  weight_nonneg i j p:=by cases i with
    | inl q=>exact S.weight_nonneg q.val j p
    | inr q=>norm_num

theorem actualPhysicalAFPaths_signed (S:PathMatrix (Slot N) (Slot M))(z:ℂ):
    signed (actualPhysicalAFPaths S z)=actualPhysicalAF (signed S) z:=by
  ext i j
  cases i with
  | inl p=>simp [signed,actualPhysicalAFPaths,actualPhysicalAF]
  | inr q=>simp [signed,actualPhysicalAFPaths,actualPhysicalAF,Finset.mul_sum]

theorem actualPhysicalAGPaths_signed (S:PathMatrix (Slot N) (Slot M))(z:ℂ):
    signed (actualPhysicalAGPaths S z)=actualPhysicalAG (signed S) z:=by
  ext i j
  cases i with
  | inl p=>simp [signed,actualPhysicalAGPaths,actualPhysicalAG,Finset.mul_sum]
  | inr q=>simp [signed,actualPhysicalAGPaths,actualPhysicalAG]

/-- Direct actual real compression Gram on the genuine chiral
codomain. For complex wave the analytic continuation uses the
zero-wave inverse perturbation, NOT conjTranspose at z≠real. -/
def actualPhysicalCompressionGramPath (S:PathMatrix (Slot N) (Slot M))
    (B P:PathMatrix (Slot N) (Slot N))(Hc:PathMatrix (Slot M) (Slot M)):
    PathMatrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M):=
  actualZPath (actualPhysicalAFPaths S 0) (actualPhysicalAGPaths S 0) B P Hc

/-- Exact occupied projector path and physical open/pair end matrices
from this ONE actual inverse path. No independently fit K or T. -/
def actualPhysicalCompressionKTPath (S:PathMatrix (Slot N) (Slot M))
    (B P:PathMatrix (Slot N) (Slot N))(Hc:PathMatrix (Slot M) (Slot M))
    (Zinv:PathMatrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M)):
    PathMatrix (Slot N⊕Slot M) (ActualCompressionCodomain N M):=
  actualKTPath (actualPhysicalAFPaths S 0) (actualPhysicalAGPaths S 0) B P Hc Zinv

def actualPhysicalCompressionMPath (S:PathMatrix (Slot N) (Slot M))
    (B P:PathMatrix (Slot N) (Slot N))(Hc:PathMatrix (Slot M) (Slot M))
    (Zinv:PathMatrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M)):
    PathMatrix (Slot N) (Slot N):=
  occupiedPath B (leftPath (actualPhysicalCompressionKTPath S B P Hc Zinv))
    (actualPhysicalAFPaths S 0)

def actualPhysicalCompressionEhPath (S:PathMatrix (Slot N) (Slot M))
    (B P:PathMatrix (Slot N) (Slot N))(H Hc:PathMatrix (Slot M) (Slot M))
    (Zinv:PathMatrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M)):
    PathMatrix (Slot N) (Slot M):=
  holePath B (leftPath (actualPhysicalCompressionKTPath S B P Hc Zinv))
    (actualPhysicalAGPaths S 0) H

def actualPhysicalCompressionEpPath (S:PathMatrix (Slot N) (Slot M))
    (B P:PathMatrix (Slot N) (Slot N))(Hc:PathMatrix (Slot M) (Slot M))
    (Zinv:PathMatrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M)):
    PathMatrix (Slot M) (Slot N):=
  particleAdjPath (rightPath (actualPhysicalCompressionKTPath S B P Hc Zinv))
    (actualPhysicalAFPaths S 0)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalAFPaths_signed
#print axioms Step17Source.Occupied.Marked.actualPhysicalAGPaths_signed
