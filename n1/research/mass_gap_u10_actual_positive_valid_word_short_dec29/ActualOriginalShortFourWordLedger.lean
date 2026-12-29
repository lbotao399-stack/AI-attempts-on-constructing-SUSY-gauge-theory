import XuGap.ActualOriginalShortOddReadError
import XuGap.OriginalU10ShortSlabWord851
noncomputable section
namespace XuGap.NativeSchwartz
/-- Six ordered subwords of the literal Eq14 four-slot reflected
positive-time slab, in the three signed partition pairs. -/
def actualShortFourPair (ε T:ℝ) (i:Fin 6):List OriginalU10ShortAtom851:=
  let a:OriginalU10ShortAtom851:=⟨true,-(ε+T)⟩
  let b:OriginalU10ShortAtom851:=⟨false,-(ε+T)⟩
  let c:OriginalU10ShortAtom851:=⟨true,ε+T⟩
  let d:OriginalU10ShortAtom851:=⟨false,ε+T⟩
  [ [a,b], [c,d], [a,c], [b,d], [a,d], [b,c] ].getD i.val []
def actualShortFourSign (i:Fin 3):ℂ:=if i=1 then -1 else 1
theorem actualShortFourSign_norm (i:Fin 3):‖actualShortFourSign i‖≤1:=by
  unfold actualShortFourSign
  split <;> simp
/-- The exact finite partition ledger on the original literal word.
C, R, D are the original connected, raw, and flat connected reads of
a labelled subword; G is its free cumulant. Same source maps serve
all six proper subwords and the whole word (no fitted separate arrays).
The premises are precisely (11), Lemma5, (28), (30), and free Wick. -/
theorem actualShortFourWordLedger_error {W:Type} (ε T:ℝ)
    (ω:List W→ℂ) (atom:OriginalU10ShortAtom851→W)
    (C R D G free:List OriginalU10ShortAtom851→ℂ)
    (r0 r1 r2 r3 r:ℝ) (hr:0≤r) (he:0≤r1+r2+r3)
    (hPhys:‖ω ((originalU10ShortFourWord851 ε T).map atom)-
      (C (originalU10ShortFourWord851 ε T)+
        ∑ i:Fin 3,actualShortFourSign i*C (actualShortFourPair ε T ⟨2*i.val,by omega⟩)*
          C (actualShortFourPair ε T ⟨2*i.val+1,by omega⟩))‖≤r0)
    (hFree:free (originalU10ShortFourWord851 ε T)=G (originalU10ShortFourWord851 ε T)+
      ∑ i:Fin 3,actualShortFourSign i*G (actualShortFourPair ε T ⟨2*i.val,by omega⟩)*
        G (actualShortFourPair ε T ⟨2*i.val+1,by omega⟩))
    (h1:∀ i:Fin 6,‖C (actualShortFourPair ε T i)-R (actualShortFourPair ε T i)‖≤r1)
    (h2:∀ i:Fin 6,‖R (actualShortFourPair ε T i)-D (actualShortFourPair ε T i)‖≤r2)
    (h3:∀ i:Fin 6,‖D (actualShortFourPair ε T i)-G (actualShortFourPair ε T i)‖≤r3)
    (h14:‖C (originalU10ShortFourWord851 ε T)-R (originalU10ShortFourWord851 ε T)‖≤r1)
    (h24:‖R (originalU10ShortFourWord851 ε T)-D (originalU10ShortFourWord851 ε T)‖≤r2)
    (h34:‖D (originalU10ShortFourWord851 ε T)-G (originalU10ShortFourWord851 ε T)‖≤r3)
    (hG:∀ i:Fin 6,‖G (actualShortFourPair ε T i)‖≤r):
    ‖ω ((originalU10ShortFourWord851 ε T).map atom)-free (originalU10ShortFourWord851 ε T)‖≤
      r0+(r1+r2+r3)+3*((r1+r2+r3)*(2*r+(r1+r2+r3))):=by
  exact actualOriginalShortOddFour_error _ _ _ _ _ _
    (fun i=>C (actualShortFourPair ε T i)) (fun i=>R (actualShortFourPair ε T i))
    (fun i=>D (actualShortFourPair ε T i)) (fun i=>G (actualShortFourPair ε T i))
    actualShortFourSign r0 r1 r2 r3 r hr he actualShortFourSign_norm hG
    hPhys hFree h1 h2 h3 h14 h24 h34
/-- Same source maps, literal two-odd-label read. No singleton
or odd-cardinality partition contributes. -/
theorem actualShortTwoWordLedger_error {W:Type}
    (ω:List W→ℂ) (atom:OriginalU10ShortAtom851→W)
    (C R D G free:List OriginalU10ShortAtom851→ℂ)
    (r0 r1 r2 r3:ℝ)
    (h0:‖ω (originalU10ShortTwoWord851.map atom)-C originalU10ShortTwoWord851‖≤r0)
    (h1:‖C originalU10ShortTwoWord851-R originalU10ShortTwoWord851‖≤r1)
    (h2:‖R originalU10ShortTwoWord851-D originalU10ShortTwoWord851‖≤r2)
    (h3:‖D originalU10ShortTwoWord851-G originalU10ShortTwoWord851‖≤r3)
    (hFree:free originalU10ShortTwoWord851=G originalU10ShortTwoWord851):
    ‖ω (originalU10ShortTwoWord851.map atom)-free originalU10ShortTwoWord851‖≤r0+r1+r2+r3:=by
  rw [hFree]
  exact actualOriginalShortOddTwo_error _ _ _ _ _ _ _ _ _ h0 h1 h2 h3
#print axioms actualShortTwoWordLedger_error
#print axioms actualShortFourSign_norm
#print axioms actualShortFourWordLedger_error
end XuGap.NativeSchwartz
