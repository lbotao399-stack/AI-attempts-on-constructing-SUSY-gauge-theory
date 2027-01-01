import ActualOldPhysicalFactorWordBranchPhase432

/-! Exact original raw polynomial monomial coefficient and its
actual factorAt choice branch. An eigenpolynomial's every
nonzero literal coefficient has the correct phase, not only
the sum; numbered slots of each nonzero physical branch carry
that same phase. -/
noncomputable section
open LatticeGap LatticeCharacter LatticeDag.Exchange OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
namespace OrderedIndex
variable {n:ℕ}[NeZero n]

theorem actualOldMonomialEigenphase432 (P:Raw)(z:ℂ)
    (h:rawQuarter P=z•P)(w:List Factor)(hn:coeffL w P≠0):
    weight w=z:=by
  have he:=coeff_quarter w P
  rw [h,map_smul,smul_eq_mul] at he
  exact (mul_right_cancel₀ hn he).symm

theorem actualOldPhysicalEigenBranchPhase432 (a:ℝ)(U:Config n)(x:Site n)
    (P:Raw)(z:ℂ)(h:rawQuarter P=z•P)(w:List Factor)
    (hw:coeffL w P≠0)
    (b:ActualOldRawFactorBranch432 n)
    (hb:b∈actualOldPhysicalWordBranches432 a U x w)(hn:b.1≠0):
    (b.2.map actualOldNativeSlotPhase432).prod=z:=
  (actualOldPhysicalWordBranchPhase432 a U x w b hb hn).trans
    (actualOldMonomialEigenphase432 P z h w hw)

theorem actualOldPhysicalRawMonAppend432 (u v:List (Slot n)):
    mon (u++v)=mon u*mon v:=by
  induction u with
  | nil=>simp [mon_nil]
  | cons i u ih=>rw [List.cons_append,mon_cons,ih,mon_cons,mul_assoc]

theorem actualOldPhysicalWordBranchRead432 (a:ℝ)(U:Config n)(x:Site n)(w:List Factor):
    polyAt a U x (word w)=
      ((actualOldPhysicalWordBranches432 a U x w).map (fun b=>b.1•mon b.2)).sum:=by
  induction w with
  | nil=>simp [word,actualOldPhysicalWordBranches432,mon_nil]
  | cons p ps ih=>
    rw [show word (p::ps)=FreeAlgebra.ι ℂ p*word ps from rfl,
      map_mul,actualOldPhysicalFactorBranchRead432,ih]
    simp only [actualOldPhysicalWordBranches432,List.map_flatMap,List.sum_flatten,List.map_map]
    have hExpand:∀(f:List (ActualOldRawFactorBranch432 n))(g:List (ActualOldRawFactorBranch432 n)),
      ((f.map fun b=>b.1•mon b.2).sum)*((g.map fun d=>d.1•mon d.2).sum)=
        ((f.map fun b=>(g.map fun d=>(b.1*d.1)•mon (b.2++d.2)).sum)).sum:=by
      intro f g
      induction f with
      | nil=>simp
      | cons b f ih=>
        rw [List.map_cons,List.sum_cons,add_mul,ih,List.map_cons,List.sum_cons]
        congr 1
        induction g with
        | nil=>simp
        | cons d g hg=>
          simp only [List.map_cons,List.sum_cons,mul_add,hg,actualOldPhysicalRawMonAppend432]
          rw [smul_mul_smul_comm]
    exact hExpand _ _

end OrderedIndex
