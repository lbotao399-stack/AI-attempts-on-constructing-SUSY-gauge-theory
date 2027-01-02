import ActualExplicitMasterRegionChoicesJan02

/-! Use the regenerated local original finite region bank on
one actual intrinsic owner, not a global selection index.
The original region word is decoded by its exact full
structural label, including complete bare/ad/tail routes.
A duplicate label is a failed source receipt, not silently
deduplicated. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Choice Label Owner Word:Type}[DecidableEq Label]
variable (labels:List Choice)(encode:Choice→Label)

/-- Literal original source ordinal in the locally regenerated
finite region choice roster. No numerical coefficient test. -/
def actualIntrinsicRegionLocalOccurrencesJan02(l:Label):Finset (Fin labels.length):=
  Finset.univ.filter (fun i=>encode (labels.get i)=l)

def actualIntrinsicRegionLocalChoiceJan02(l:Label):Option Choice:=by
  classical
  let I:=actualIntrinsicRegionLocalOccurrencesJan02 labels encode l
  exact if h:I.card=1 then
    some (labels.get (Classical.choose (Finset.card_pos.mp (by omega:I.card>0))))
    else none

/-- The occurrence roster is a singleton for the true source
when the original exact finite bank has distinct encoded
structural choices. This uses indexed injectivity, not an
assumption that numerically equal coefficients are unique. -/
theorem actualIntrinsicRegionOccurrenceSingletonJan02
    (hinj:Function.Injective (fun i:Fin labels.length=>encode (labels.get i)))
    (i:Fin labels.length):
    actualIntrinsicRegionLocalOccurrencesJan02 labels encode
      (encode (labels.get i))={i}:=by
  ext j
  simp [actualIntrinsicRegionLocalOccurrencesJan02,hinj.eq_iff]

theorem actualIntrinsicRegionLocalChoice_exactJan02
    (hinj:Function.Injective (fun i:Fin labels.length=>encode (labels.get i)))
    (i:Fin labels.length):
    actualIntrinsicRegionLocalChoiceJan02 labels encode (encode (labels.get i))=
      some (labels.get i):=by
  classical
  unfold actualIntrinsicRegionLocalChoiceJan02
  let I:=actualIntrinsicRegionLocalOccurrencesJan02 labels encode
    (encode (labels.get i))
  have hI:I={i}:=actualIntrinsicRegionOccurrenceSingletonJan02 labels encode hinj i
  have hcard:I.card=1:=by simp [hI]
  rw [dif_pos hcard]
  have hi:Classical.choose (Finset.card_pos.mp (by omega:I.card>0))∈I:=
    Classical.choose_spec (Finset.card_pos.mp (by omega:I.card>0))
  rw [hI] at hi
  simpa only [Finset.mem_singleton.mp hi]

/-- The same exact structural owner priority (original stored
auxiliary rank) gives the fixed reverse expansion order.
Do not sort region words by their numerical coefficient.
The original common-chart receiver itself reverses its
chronological input; use the chronological function below
to avoid reversing the selected word twice. -/
def actualIntrinsicRegionReadOrderJan02 (owner:Label→Owner)(rank:Owner→ℕ)
    (ls:List Label):List Label:=
  ls.mergeSort (fun a b=>rank (owner a)≥rank (owner b))

/-- Actual original common-chart argument order: one reverse of
the original reversed physical expansion order. -/
def actualIntrinsicRegionChronologicalOrderJan02 (owner:Label→Owner)(rank:Owner→ℕ)
    (ls:List Label):List Label:=
  (actualIntrinsicRegionReadOrderJan02 owner rank ls).reverse

/-- The per-owner actual finite source receiver may reject a
missing label. No fake zero word, no unavailable ordinal
substituted by a different local region. -/
def actualIntrinsicRegionWordsDecodeJan02
    (decode:Label→Option Word):List Label→Option (List Word)
  | []=>some []
  | l::ls=>do let w←decode l; let ws←actualIntrinsicRegionWordsDecodeJan02 decode ls; pure (w::ws)

end
end Step17Source.Occupied.Marked
