import ActualFirstRawHardStationaryTree432
import ActualFirstUncutPhysicalCurlRebind432

/-! Exact actual raw hard-fine tree-root insertion path. True tree
read zeros, actual stored positive edge, reversed second tree
path, and root gauge scalar telescope. No fictitious independent
MID line or periodic shortest substitute. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948
variable {K:ℕ+}

def actualPhysicalLinearReverseRoute432 (p:List Step):List Step:=p.reverse.map reverseStep

theorem actualPhysicalLinearRouteEnd_append432 (x:Paper.Lattice K)(p q:List Step):
    actualOccupiedPaperRouteEnd x (p++q)=
      actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [List.cons_append,actualOccupiedPaperRouteEnd,ih]

theorem actualPhysicalLinearRead_append432 (A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(p q:List Step):
    actualPhysicalLinearPathRead432 A c x (p++q)=
      actualPhysicalLinearPathRead432 A c x p+
      actualPhysicalLinearPathRead432 A c (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualPhysicalLinearPathRead432,actualOccupiedPaperRouteEnd]
  | cons s p ih=>
    simp only [List.cons_append,actualPhysicalLinearPathRead432,actualOccupiedPaperRouteEnd,ih]
    ring

theorem actualPhysicalLinearStepEnd_cancel432 (x:Paper.Lattice K)(s:Step):
    actualOccupiedPaperEnd (actualOccupiedPaperEnd x s) (reverseStep s)=x:=by
  cases s <;> simp [actualOccupiedPaperEnd,reverseStep]

theorem actualPhysicalLinearStepRead_cancel432 (A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(s:Step):
    actualPhysicalLinearStepRead432 A c x s+
      actualPhysicalLinearStepRead432 A c (actualOccupiedPaperEnd x s) (reverseStep s)=0:=by
  cases s <;> simp [actualPhysicalLinearStepRead432,actualOccupiedPaperEnd,
    actualOccupiedPaperPositiveRead,reverseStep]

theorem actualPhysicalLinearReverseEnd432 (x:Paper.Lattice K)(p:List Step):
    actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p) (actualPhysicalLinearReverseRoute432 p)=x:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualPhysicalLinearReverseRoute432,List.reverse_cons,List.map_append,
      List.map_cons,List.map_nil,actualOccupiedPaperRouteEnd,actualPhysicalLinearRouteEnd_append432]
    rw [show actualOccupiedPaperRouteEnd
      (actualOccupiedPaperRouteEnd (actualOccupiedPaperEnd x s) p)
      (p.reverse.map reverseStep)=actualOccupiedPaperEnd x s from ih _]
    simp only [actualOccupiedPaperRouteEnd,actualPhysicalLinearStepEnd_cancel432]

theorem actualPhysicalLinearReverseRead432 (A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(p:List Step):
    actualPhysicalLinearPathRead432 A c (actualOccupiedPaperRouteEnd x p)
      (actualPhysicalLinearReverseRoute432 p)= -actualPhysicalLinearPathRead432 A c x p:=by
  induction p generalizing x with
  | nil=>simp [actualPhysicalLinearReverseRoute432,actualPhysicalLinearPathRead432,actualOccupiedPaperRouteEnd]
  | cons s p ih=>
    simp only [actualPhysicalLinearReverseRoute432,List.reverse_cons,List.map_append,
      List.map_cons,List.map_nil,actualOccupiedPaperRouteEnd,actualPhysicalLinearRead_append432]
    rw [show actualPhysicalLinearPathRead432 A c
      (actualOccupiedPaperRouteEnd (actualOccupiedPaperEnd x s) p)
      (p.reverse.map reverseStep)= -actualPhysicalLinearPathRead432 A c (actualOccupiedPaperEnd x s) p from ih _]
    rw [show actualOccupiedPaperRouteEnd
      (actualOccupiedPaperRouteEnd (actualOccupiedPaperEnd x s) p)
      (p.reverse.map reverseStep)=actualOccupiedPaperEnd x s from actualPhysicalLinearReverseEnd432 _ _]
    simp only [actualPhysicalLinearPathRead432,add_zero]
    linarith [actualPhysicalLinearStepRead_cancel432 A c x s]

/-- Exact physical scalar gradient telescopes along the actual
signed ordered path, including negative stored predecessor. -/
theorem actualPhysicalGradientPath432 (φ:Paper.Lattice K→Fin 3→ℝ)(c:Fin 3)
    (x:Paper.Lattice K)(p:List Step):
    actualPhysicalLinearPathRead432 (actualPhysicalGradient432 φ) c x p=
      φ (actualOccupiedPaperRouteEnd x p) c-φ x c:=by
  induction p generalizing x with
  | nil=>simp [actualPhysicalLinearPathRead432,actualOccupiedPaperRouteEnd]
  | cons s p ih=>
    cases s <;> simp [actualPhysicalLinearPathRead432,actualPhysicalLinearStepRead432,
      actualPhysicalGradient432,actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,ih] <;> ring

theorem actualPhysicalLinearPathSub432 (A B:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(p:List Step):
    actualPhysicalLinearPathRead432 (A-B) c x p=
      actualPhysicalLinearPathRead432 A c x p-actualPhysicalLinearPathRead432 B c x p:=by
  induction p generalizing x with
  | nil=>simp [actualPhysicalLinearPathRead432]
  | cons s p ih=>
    cases s <;> simp [actualPhysicalLinearPathRead432,actualPhysicalLinearStepRead432,Pi.sub_apply,ih] <;> ring

/-- Physical path read sup cap on the exact stored read list,
including repeated occurrences in its ordered length. -/
theorem actualPhysicalLinearPathReadBound432 (A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(p:List Step)(δ:ℝ)(hδ:0≤δ)
    (h:∀e∈actualOccupiedPaperReadList x p,|A (e,c)|≤δ):
    |actualPhysicalLinearPathRead432 A c x p|≤(p.length:ℝ)*δ:=by
  induction p generalizing x with
  | nil=>simp [actualPhysicalLinearPathRead432]
  | cons s p ih=>
    have hh:|actualPhysicalLinearStepRead432 A c x s|≤δ:=by
      have he:=h (actualOccupiedPaperPositiveRead x s) (by simp [actualOccupiedPaperReadList])
      cases s <;> simpa [actualPhysicalLinearStepRead432] using he
    have ht:∀e∈actualOccupiedPaperReadList (actualOccupiedPaperEnd x s) p,|A (e,c)|≤δ:=by
      intro e he
      exact h e (by simp only [actualOccupiedPaperReadList,List.mem_cons];exact Or.inr he)
    calc
      _≤|actualPhysicalLinearStepRead432 A c x s|+
        |actualPhysicalLinearPathRead432 A c (actualOccupiedPaperEnd x s) p|:=by
          rw [actualPhysicalLinearPathRead432];exact abs_add_le _ _
      _≤δ+(p.length:ℝ)*δ:=add_le_add hh (ih _ ht)
      _=_:=by simp [Nat.cast_succ] <;> ring

/-- Actual root-y to root-z path through the true positive stored
fine edge and its two original chosen tree paths. -/
def actualPhysicalTreeEdgePath432 (T:ActualStationaryPaperTree K)(e:Paper.Lattice K×Fin 4):List Step:=
  T.route e.1++[.inl e.2]++actualPhysicalLinearReverseRoute432 (T.route (e.1+Paper.unitStep e.2))

theorem actualPhysicalTreeEdgePath_end432 (T:ActualStationaryPaperTree K)(e:Paper.Lattice K×Fin 4):
    actualOccupiedPaperRouteEnd (T.root e.1) (actualPhysicalTreeEdgePath432 T e)=
      T.root (e.1+Paper.unitStep e.2):=by
  unfold actualPhysicalTreeEdgePath432
  rw [actualPhysicalLinearRouteEnd_append432,T.endpoint,actualPhysicalLinearRouteEnd_append432]
  change actualOccupiedPaperRouteEnd (e.1+Paper.unitStep e.2)
    (actualPhysicalLinearReverseRoute432 (T.route (e.1+Paper.unitStep e.2)))=_
  let y:=e.1+Paper.unitStep e.2
  calc
    _=actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd (T.root y) (T.route y))
        (actualPhysicalLinearReverseRoute432 (T.route y)):=
      congrArg (fun v=>actualOccupiedPaperRouteEnd v (actualPhysicalLinearReverseRoute432 (T.route y)))
        (T.endpoint y).symm
    _=T.root y:=actualPhysicalLinearReverseEnd432 _ _

/-- True physical stored tree support: the actual union of original
chosen root path reads. This is the same active tree definition in
actualOrdinaryStationaryTreeLinks, never inferred from A(e)=0. -/
theorem actualPhysicalTreeEdgePath_value432 (T:ActualStationaryPaperTree K)
    (A:ActualPhysicalFlatPotential432 K)(e:Paper.Lattice K×Fin 4)(c:Fin 3)
    (hTree:∀l∈actualOrdinaryStationaryTreeLinks T,A (l,c)=0):
    actualPhysicalLinearPathRead432 A c (T.root e.1) (actualPhysicalTreeEdgePath432 T e)=A (e,c):=by
  classical
  have hz:∀x:Paper.Lattice K,actualPhysicalLinearPathRead432 A c (T.root x) (T.route x)=0:=by
    intro x
    apply actualPhysicalLinearPathZero432
    intro l hl
    apply hTree
    unfold actualOrdinaryStationaryTreeLinks
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩
  unfold actualPhysicalTreeEdgePath432
  rw [actualPhysicalLinearRead_append432,hz,T.endpoint,actualPhysicalLinearRead_append432]
  change 0+(A (e,c)+0)+actualPhysicalLinearPathRead432 A c
    (e.1+Paper.unitStep e.2) (actualPhysicalLinearReverseRoute432 (T.route (e.1+Paper.unitStep e.2)))=A (e,c)
  let y:=e.1+Paper.unitStep e.2
  have hr:actualPhysicalLinearPathRead432 A c y (actualPhysicalLinearReverseRoute432 (T.route y))=0:=by
    calc
      _=actualPhysicalLinearPathRead432 A c
        (actualOccupiedPaperRouteEnd (T.root y) (T.route y))
          (actualPhysicalLinearReverseRoute432 (T.route y)):=
        congrArg (fun v=>actualPhysicalLinearPathRead432 A c v
          (actualPhysicalLinearReverseRoute432 (T.route y))) (T.endpoint y).symm
      _= -actualPhysicalLinearPathRead432 A c (T.root y) (T.route y):=
        actualPhysicalLinearReverseRead432 _ _ _ _
      _=0:=by rw [hz,neg_zero]
  rw [hr]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalGradientPath432
#print axioms Step17Source.Occupied.Marked.actualPhysicalTreeEdgePath_end432
#print axioms Step17Source.Occupied.Marked.actualPhysicalTreeEdgePath_value432
