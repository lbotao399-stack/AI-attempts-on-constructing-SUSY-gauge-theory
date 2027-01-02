import ActualFirstMixedRawCompulsory432
import ActualFirstRawTopNumberedNumeric432

/-! Exact complete physical mask intersection at every
startup F/C root, route reanchor, null/Bianchi and tensor
conversion. Only true positive raw plaquette threshold
tests, not generic hard chart failures, can emit K flags.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped Classical BigOperators
variable {n:ℕ}[NeZero n]

/-- Literal closed test complement of original D={chord>t}.
The exact original relaxed threshold (in its original signed
geometry) is retained after physical face reindex, not recomputed
on an unrelated lower-corner coordinate. -/
structure ActualFirstStartupGoodTest432 (n:ℕ)(t:ℝ) where
  face:OldPlaquetteIndex n
  positive:face.2.1<face.2.2
  bound:ℝ
  boundMin:t≤bound

def actualFirstStartupTestChord432 {t:ℝ}
    (U:Config n)(g:ActualFirstStartupGoodTest432 n t):ℝ:=
  Real.sqrt (actualChordSquared (plaquette U g.face.1 g.face.2.1 g.face.2.2))

def actualFirstStartupTestGood432 {t:ℝ}
    (U:Config n)(g:ActualFirstStartupGoodTest432 n t):Prop:=
  actualFirstStartupTestChord432 U g≤g.bound

def actualFirstStartupMaskGood432 {t:ℝ}(U:Config n)
    (G:Finset (ActualFirstStartupGoodTest432 n t)):Prop:=
  ∀g∈G,actualFirstStartupTestGood432 U g

theorem actualFirstStartupMaskSubset432 {t:ℝ}(U:Config n)
    {G H:Finset (ActualFirstStartupGoodTest432 n t)}(h:G⊆H)
    (hH:actualFirstStartupMaskGood432 U H):actualFirstStartupMaskGood432 U G:=
  fun g hg=>hH g (h hg)

/-- Each failed new physical test has a genuine existing raw
flag, even if threshold belongs to original relaxed selector. -/
theorem actualFirstStartupFailedTestFlag432 {t:ℝ}(U:Config n)
    (g:ActualFirstStartupGoodTest432 n t)(hf:¬actualFirstStartupTestGood432 U g):
    g.face∈actualOldStartupFailed432 t U:=by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,g.positive,?_⟩
  exact lt_of_le_of_lt g.boundMin (lt_of_not_ge hf)

def actualFirstStartupFailedTestRoster432 {t:ℝ}(U:Config n)
    (G:Finset (ActualFirstStartupGoodTest432 n t)):Finset (ActualFirstStartupGoodTest432 n t):=
  G.filter (fun g=>¬actualFirstStartupTestGood432 U g)

theorem actualFirstStartupMaskFailureNonempty432 {t:ℝ}(U:Config n)
    (G:Finset (ActualFirstStartupGoodTest432 n t))(hf:¬actualFirstStartupMaskGood432 U G):
    (actualFirstStartupFailedTestRoster432 U G).Nonempty:=by
  by_contra! hnone
  apply hf
  intro g hg
  by_contra hh
  exact hnone ⟨g,Finset.mem_filter.mpr ⟨hg,hh⟩⟩

/-- Exact complete new intersection for the entire finite
rewrite group: all inherited old physical tests plus each
new physical requirement. No translated mask substitution. -/
def actualFirstStartupCommonMask432 {A:Type}{t:ℝ}(keep:Finset A)
    (old:A→Finset (ActualFirstStartupGoodTest432 n t))
    (extra:Finset (ActualFirstStartupGoodTest432 n t)):
    Finset (ActualFirstStartupGoodTest432 n t):=
  keep.biUnion old∪extra

theorem actualFirstStartupCommonMaskContains432 {A:Type}{t:ℝ}(keep:Finset A)
    (old:A→Finset (ActualFirstStartupGoodTest432 n t))
    (extra:Finset (ActualFirstStartupGoodTest432 n t))(a:A)(ha:a∈keep):
    old a⊆actualFirstStartupCommonMask432 keep old extra:=by
  intro p hp
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a,ha,hp⟩)

/-- Full inherited value on valid OLD good domain only.
No evaluation of any newly generated path/cube worker at
a point where the stronger common mask fails. -/
def actualFirstStartupMaskAttachment432 {t:ℝ}(U:Config n)
    (old new:Finset (ActualFirstStartupGoodTest432 n t))(v:Config n→ℂ):ℂ:=
  if actualFirstStartupMaskGood432 U old∧¬actualFirstStartupMaskGood432 U new then v U else 0

def actualFirstStartupMaskedValue432 {t:ℝ}(U:Config n)
    (G:Finset (ActualFirstStartupGoodTest432 n t))(v:Config n→ℂ):ℂ:=
  if actualFirstStartupMaskGood432 U G then v U else 0

theorem actualFirstStartupMaskSplitExact432 {t:ℝ}(U:Config n)
    (old new:Finset (ActualFirstStartupGoodTest432 n t))(v:Config n→ℂ)(hSub:old⊆new):
    actualFirstStartupMaskedValue432 U old v=
      actualFirstStartupMaskedValue432 U new v+actualFirstStartupMaskAttachment432 U old new v:=by
  by_cases hn:actualFirstStartupMaskGood432 U new
  · have ho:=actualFirstStartupMaskSubset432 U hSub hn
    simp [actualFirstStartupMaskedValue432,actualFirstStartupMaskAttachment432,hn,ho]
  · by_cases ho:actualFirstStartupMaskGood432 U old <;>
      simp [actualFirstStartupMaskedValue432,actualFirstStartupMaskAttachment432,hn,ho]

/-- Exact original chronological local rewrite identity under
mask refinement. Input is the complete true source list;
new values are its actual numerical unmasked rewrite, proved
equal ON the common good hull. This universally reuses
physical mask stage algebra, not a source of invented equality. -/
theorem actualFirstStartupMaskRewriteExact432 {A B:Type}{t:ℝ}(U:Config n)
    (oldKeep:Finset A)(newKeep:Finset B)
    (oldMask:A→Finset (ActualFirstStartupGoodTest432 n t))
    (extra:Finset (ActualFirstStartupGoodTest432 n t))
    (f:A→Config n→ℂ)(g:B→Config n→ℂ)
    (hEq:actualFirstStartupMaskGood432 U (actualFirstStartupCommonMask432 oldKeep oldMask extra)→
      (∑i∈oldKeep,f i U)=∑j∈newKeep,g j U):
    (∑i∈oldKeep,actualFirstStartupMaskedValue432 U (oldMask i) (f i))=
      (∑j∈newKeep,actualFirstStartupMaskedValue432 U
        (actualFirstStartupCommonMask432 oldKeep oldMask extra) (g j))+
      ∑i∈oldKeep,actualFirstStartupMaskAttachment432 U (oldMask i)
        (actualFirstStartupCommonMask432 oldKeep oldMask extra) (f i):=by
  let G:=actualFirstStartupCommonMask432 oldKeep oldMask extra
  calc
    _=∑i∈oldKeep,(actualFirstStartupMaskedValue432 U G (f i)+
      actualFirstStartupMaskAttachment432 U (oldMask i) G (f i)):=by
      apply Finset.sum_congr rfl
      intro i hi
      exact actualFirstStartupMaskSplitExact432 U (oldMask i) G (f i)
        (actualFirstStartupCommonMaskContains432 oldKeep oldMask extra i hi)
    _=_:=by
      rw [Finset.sum_add_distrib]
      congr 1
      by_cases h:actualFirstStartupMaskGood432 U G
      · simpa [actualFirstStartupMaskedValue432,h,G] using hEq h
      · simp [actualFirstStartupMaskedValue432,h,G]

/-- Exact raw physical failed face owner; use original
fixed priority order to choose representative before graph.
All other failed and successful reads remain in support. -/
def actualFirstStartupMaskFailedOwner432 {t:ℝ}(U:Config n)(halo:ℕ)
    (G:Finset (ActualFirstStartupGoodTest432 n t))(hf:¬actualFirstStartupMaskGood432 U G):
    (actualOldStartupFlagGeometry432 t U halo).Owner432:=
  let h:=actualFirstStartupMaskFailureNonempty432 U G hf
  let g:=Classical.choose h
  let hg:¬actualFirstStartupTestGood432 U g:=(Finset.mem_filter.mp (Classical.choose_spec h)).2
  (actualOldStartupFlagGeometry432 t U halo).owner432 g.face
    (actualOldTopFailedTouched432 U t _ (actualFirstStartupFailedTestFlag432 U g hg))


/-- Every failed physical witness joins through its full
registered new-read hull. This set may contain several
INITIAL owners; actual final merged K contains all of them.
A representative does not justify dropping other owners. -/
def actualFirstStartupMaskFailedOwners432 {t:ℝ}(U:Config n)(halo:ℕ)
    (G:Finset (ActualFirstStartupGoodTest432 n t)):
    Finset (actualOldStartupFlagGeometry432 t U halo).Owner432:=by
  classical
  exact (actualFirstStartupFailedTestRoster432 U G).attach.image (fun g=>
    (actualOldStartupFlagGeometry432 t U halo).owner432 g.val.face
      (actualOldTopFailedTouched432 U t _
        (actualFirstStartupFailedTestFlag432 U g.val (Finset.mem_filter.mp g.property).2)))

end Step17Source.Occupied.Marked
