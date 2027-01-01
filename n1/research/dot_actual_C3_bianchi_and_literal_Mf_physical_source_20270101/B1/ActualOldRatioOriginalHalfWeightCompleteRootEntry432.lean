import OriginalActualRatioHalfWeightChain851
import B7ActualOldFactorRootHitLocalMass432

/-! Direct original half-weight root entry supplier from true
4ρ weighted ordinary matrix row AND column source and exact
physical shell bounds. Complete read locality is conditional
on actual nonzero positive price only: zero-labelled paths
retain their full structural graph packet. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRatioHalfWeightChain851 XuGap.ActualPrincipalPathPower851
  XuGap.ActualRowColQuadratic851
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {G Site:Type}[Fintype G][DecidableEq G][DecidableEq Site]
variable (A:Matrix G G ℝ)(d:G→G→ℝ)(ρ εr εc Sr Sc:ℝ)
variable (hdr:∀i j,d i j=d j i)
variable (her:0≤εr)(hec:0≤εc)
variable (hAr:∀i,(∑j:G,weightAbs d (4*ρ) A i j)≤εr)
variable (hAc:∀j,(∑i:G,weightAbs d (4*ρ) A i j)≤εc)
variable (hSr:∀i,(∑j:G,Real.exp(-ρ*d i j))≤Sr)
variable (hSc:∀j,(∑i:G,Real.exp(-ρ*d i j))≤Sc)
local notation "K"=>halfWeight d ρ A

theorem actualOldRatioOriginalHalfWeightRow432(i:G):
    (∑j:G,K i j)≤Real.sqrt εr*Sr:=by
  have hr:=actualHalfWeightRows d ρ εr Sr A her hAr hSr i
  simpa [show ∀j:G,|K i j|=K i j from
    fun j=>abs_of_nonneg (halfWeight_nonneg d ρ A i j)] using hr

theorem actualOldRatioOriginalHalfWeightCol432(j:G):
    (∑i:G,K i j)≤Real.sqrt εc*Sc:=by
  have hA':∀i,(∑j:G,weightAbs d (4*ρ) A.transpose i j)≤εc:=by
    intro i
    simpa [weightAbs,Matrix.transpose_apply,hdr] using hAc i
  have hS':∀i,(∑j:G,Real.exp(-ρ*d i j))≤Sc:=by
    intro i
    simpa [hdr] using hSc i
  have h:=actualHalfWeightRows d ρ εc Sc A.transpose hec hA' hS' j
  have he:∀i:G,|halfWeight d ρ A.transpose j i|=K i j:=fun i=>by
    rw [abs_of_nonneg (halfWeight_nonneg d ρ A.transpose j i)]
    unfold halfWeight
    rw [Matrix.transpose_apply,hdr j i]
  simpa [he,rowCap] using h

variable (reads:G→G→Finset Site)(o:Site)(near:Finset G)
variable (hGeom:∀i j,o∈reads i j→K i j≠0→i∈near∨j∈near)

theorem actualOldRatioOriginalHalfWeightCompleteRootEntry432:
    (∑i:G,∑j:G,if o∈reads i j then K i j else 0)≤
      (near.card:ℝ)*(Real.sqrt εr*Sr+Real.sqrt εc*Sc):=
  actualOldFactorRootHitLocalMass432 K (fun i j=>o∈reads i j) near
    (Real.sqrt εr*Sr) (Real.sqrt εc*Sc)
    (halfWeight_nonneg d ρ A)
    (actualOldRatioOriginalHalfWeightRow432 A d ρ εr Sr her hAr hSr)
    (actualOldRatioOriginalHalfWeightCol432 A d ρ εc Sc hdr hec hAc hSc)
    hGeom

end
end Step17Source.Occupied.Marked
