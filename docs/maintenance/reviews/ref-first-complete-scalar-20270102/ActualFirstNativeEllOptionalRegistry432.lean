import ActualFirstRawSignedProtectedEllTail432
import ActualFirstEllCoefficientCover432

/-! Exact physical first optional ell registry. Integer lifted
columns, signed channels and anchor face stay distinct before
periodic evaluation. Source candidate, not a claimed definitional
equality with the missing canonical pair alias. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(R:ℕ)

abbrev ActualFirstNativeEllKey432 :=
  ActualFirstSignedChannel432 ×
  ((RegisteredFace (N*2).val × ActualFirstRawEllTailColumns432 R) ⊕
   (RegisteredFace M.val × ActualFirstOutEllTailColumns432 step R))

def actualFirstEllBoxColumns432 (B:ℕ):Finset ActualOldNativeEllColumn432:=by
  classical
  exact (Finset.univ:Finset((Fin 4→Fin (2*B+1))×HistTwo)).image
    (fun p=>(boundedLiftVector B p.1,p.2))

def actualFirstEllTailColumnRoster432 (B cut:ℕ):
    Finset {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
      actualOldNativeEllTail432 cut q.1 q.2}:=by
  classical
  exact (((actualFirstEllBoxColumns432 B).product (actualFirstEllBoxColumns432 B)).filter
    (fun q=>actualOldNativeEllTail432 cut q.1 q.2)).attach.image
    (fun q=>⟨q.1,(Finset.mem_filter.mp q.2).2⟩)

/-- Raw and output tails are different histories and cutoffs.
The two original ordered columns are never unordered or reduced
modulo the lattice period. -/
def actualFirstNativeEllKeep432 (B:ℕ):Finset (ActualFirstNativeEllKey432 N M step R):=by
  classical
  exact Finset.univ.product
    ((Finset.univ.product (actualFirstEllTailColumnRoster432 B R)).disjSum
     (Finset.univ.product (actualFirstEllTailColumnRoster432 B (R/(2*step.L)))))

variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
variable {I Rw:Type}[Fintype I][DecidableEq I][Fintype Rw]
variable (A:ActualFirstHeldPhysicalCoordinates N I Rw)
variable (χhard:Link (N*2).val→(Fin 3→ℝ)→ℝ)
variable (W:Config M.val)
variable (guardHard:ActualFirstNativeEllKey432 N M step R→Finset (Link (N*2).val))
variable (eligible:(A.used→ℝ)→ActualFirstNativeEllKey432 N M step R→Bool)

/-- One raw signed negative or outgoing positive exponent, not
two Mayer occurrences. Include additional actual guard-hard
reads beyond the complete pair's selector and path read. -/
def actualFirstNativeEllOptional432(β:ℂ)(z:A.used→ℝ)
    (k:ActualFirstNativeEllKey432 N M step R):ℂ:=by
  classical
  exact if eligible z k then
    match k.2 with
    | .inl p=>
      let S:=(actualFirstRawEllHardRead432 N cutF cutN v R k.1 p.1 p.2∪guardHard k)∩
        actualFirstHeldRegularPhysicalRoster432 A
      let h:=∏e∈S,actualHeldBroadChartValue432 A.w A.rows (Real.sqrt A.y)⁻¹ χhard
        (actualHeldCompletion A.used z A.unused) e
      if h=0 then 0 else
        Complex.exp (-β*(1/384:ℂ)*(h:ℂ)*
          (actualOldNativeEllPair432 (restrictActualRealMomentum (actualHardFineEllPhysical hard))
            (actualFirstRawSignedNativeField432 N cutF (cutN+1) k.1 (A.rawNative z))
            v.t v.rsel p.1 p.2.val.1 p.2.val.2:ℂ))-1
    | .inr p=>Complex.exp
        (actualFirstOutEllExponent432 M cutOut hard soft step v R β W k.1 p.1 p.2)-1
    else 0

end Step17Source.Occupied.Marked
