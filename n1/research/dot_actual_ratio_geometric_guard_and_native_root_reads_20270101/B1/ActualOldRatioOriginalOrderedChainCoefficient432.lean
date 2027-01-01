import ActualOldRatioOriginalPhysicalChainLabels432

/-! Direct coefficient read from immutable public original
ActualSelectedRatioOccurrence432.lean blob c7aa91cafdd01de22a027bd348d8a7f26af2bdf4.
The actual quadratic coefficient is the ordered (-E)
path followed by actual G, E=G Csym−I. Full intermediate
list remains literal; no per-entry substitution by a
summed block or new inverse. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
local notation "Mat"=>Matrix (Fin 3) (Fin 3) ℝ

def actualOldRatioPhysicalColorBlock432(A:Matrix Col Col ℝ)(i j:Link N.val):Mat:=
  fun a b=>A (i,a) (j,b)

/-- One block for every true ordered E factor at an
actual intermediate node, then the terminal G block.
Only its physical link site is used, NOT a numerical
grouped coefficient. -/
def actualOldRatioPhysicalFactorList432(A E:Matrix Col Col ℝ)
    (i j:Link N.val):List(Link N.val)→List Mat
  | []=>[actualOldRatioPhysicalColorBlock432 A i j]
  | k::ks=>actualOldRatioPhysicalColorBlock432 (-E) i k::
      actualOldRatioPhysicalFactorList432 A E k j ks

theorem actualOldRatioPhysicalFactorListLength432(A E:Matrix Col Col ℝ)
    (i j:Link N.val)(l:List(Link N.val)):
    (actualOldRatioPhysicalFactorList432 A E i j l).length=l.length+1:=by
  induction l generalizing i with
  | nil=>rfl
  | cons k ks ih=>simp [actualOldRatioPhysicalFactorList432,ih];omega

/-- Exact entry product on an ordered original color word.
Every adjacent pair of original color positions is used
once. Invalid size is a proof-only zero convention; actual
ratio words always have one more color than factors. -/
def actualOldRatioOrderedBlockEntryProd432:List Mat→List (Fin 3)→ℝ
  | [],_=>1
  | A::As,a::b::bs=>A a b*actualOldRatioOrderedBlockEntryProd432 As (b::bs)
  | _::_,_=>0

def actualOldRatioOriginalColorWord432(i j:Col)(l:List Col):List (Fin 3):=
  i.2::l.map Prod.snd++[j.2]

/-- Exact actual original numerical scalar chain, including
all signs and the literal terminal full Gram entry. -/
theorem actualOldRatioChainPhysicalEntryRead432(A E:Matrix Col Col ℝ)
    (i j:Col)(l:List Col):
    actualRatioChain A E i j l=
      actualOldRatioOrderedBlockEntryProd432
        (actualOldRatioPhysicalFactorList432 A E i.1 j.1 (l.map Prod.fst))
        (actualOldRatioOriginalColorWord432 i j l):=by
  induction l generalizing i with
  | nil=>simp [actualRatioChain,actualOldRatioOrderedBlockEntryProd432,
      actualOldRatioPhysicalFactorList432,actualOldRatioOriginalColorWord432,actualOldRatioPhysicalColorBlock432]
  | cons k ks ih=>
    simpa [actualRatioChain,actualOldRatioOrderedBlockEntryProd432,
      actualOldRatioPhysicalFactorList432,actualOldRatioOriginalColorWord432,
      actualOldRatioPhysicalColorBlock432] using
      congrArg (fun x=>-(E i k)*x) (ih k)

variable (A:Matrix Col Col ℝ)(O:NativeWindowRoster Col)(source:Col→ℝ)
variable (β:ℂ)(g:ℝ)(loc:I↪Col)(z:I→ℝ)
local notation "E"=>A*actualSymCovariance A O-1

/-- The exact original ratio exponent reentry, ordered
endpoints and beta*g²/2 paid once; terminal G and every
interior E entry from the SAME full actual matrices. -/
theorem actualOldRatioOriginalQuadraticExponentPhysicalRead432(i j:I)(x:Col)(l:List Col):
    ratioExponent A O source β g loc z (.quadratic i j x l)=
      (β*(g:ℂ)^2/2)*
      ((z i*actualOldRatioOrderedBlockEntryProd432
        (actualOldRatioPhysicalFactorList432 A E (loc i).1 (loc j).1 ((x::l).map Prod.fst))
        (actualOldRatioOriginalColorWord432 (loc i) (loc j) (x::l))*z j:ℝ):ℂ):=by
  unfold ratioExponent ratioCoefficient ratioEndpoints
  rw [actualOldRatioChainPhysicalEntryRead432]
  push_cast
  simp
  ring

/-- Exact linear coefficient source is the ACTUAL full
window residual, not an independently fitted vector. -/
theorem actualOldRatioOriginalLinearExponentPhysicalRead432(i:I):
    ratioExponent A O source β g loc z (.linear i)=
      (-β*(g:ℂ))*
        (((A*ᵥactualFullMean A O source+source) (loc i))*z i:ℝ):=by
  simp [ratioExponent,ratioCoefficient,ratioEndpoints]
  ring

end
end Step17Source.Occupied.Marked
