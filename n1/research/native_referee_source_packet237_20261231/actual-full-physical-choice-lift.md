# Actual pre-route deterministic full physical key lift (source candidate)

Companion sender-support and stable region price notes. This isolates the reason independent per-origin decorations do not duplicate actual chosen routes when target slots vary with selected word. Original complete physical signed key K (three-list type + actual physical slot) contains current chosen word via injective key:Fin n↪K. Each chosen pair path is typed by its actual signed source and target. The full physical target row, not selected-word target count, is the true original Curved/Regions row bound. No compiler/environment.

```lean
import ActualChronologicalWickRouteJoin432
import OriginalActualWickAllOutputBound851

noncomputable section
namespace Step17Source.Occupied.Marked.ActualRouteFullPhysicalChoiceLift432
open XuGap.MagneticGrid XuGap.ActualGeneratedPathRow851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948
open scoped BigOperators
variable {K Out : Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)

/-- The full physical primitive destination bank, including every
actual path to every physical signed coordinate. Open and accept
unchanged. Chosen target j is sent to literal key j. -/
abbrev FullChoice (i:Fin n):Type :=
  PathChoice (O:=OpenOccurrence key O i) (P:=fun k:K=>C.Path (key i) k)

def liftChoice (i:Fin n):ActualWickPhysicalChoice key O C i→FullChoice key O C i
  | .inl p=>.inl p
  | .inr (.inl p)=>.inr (.inl ⟨key p.1,p.2⟩)
  | .inr (.inr u)=>.inr (.inr u)

/-- Explicit left inverse on actual chosen target range. The dependent
path is only retyped by true endpoint equality; no numeric re-evaluation. -/
def unliftChoice (i:Fin n):FullChoice key O C i→Option (ActualWickPhysicalChoice key O C i)
  | .inl p=>some (.inl p)
  | .inr (.inr u)=>some (.inr (.inr u))
  | .inr (.inl p)=>by
    classical
    exact if hk:∃j,key j=p.1 then
      some (.inr (.inl ⟨Classical.choose hk,
        (Classical.choose_spec hk).symm ▸ p.2⟩)) else none

theorem unlift_lift (i:Fin n)(p:ActualWickPhysicalChoice key O C i):
    unliftChoice key O C i (liftChoice key O C i p)=some p:=by
  classical
  rcases p with p|⟨p|p⟩
  · rfl
  · rcases p with ⟨j,q⟩
    unfold liftChoice unliftChoice
    have he:∃k,key k=key j:=⟨j,rfl⟩
    rw [dif_pos he]
    have hj:Classical.choose he=j:=key.injective (Classical.choose_spec he)
    simp [hj]
  · rfl

theorem liftChoice_injective (i:Fin n):
    Function.Injective (liftChoice key O C i):=by
  intro a b h
  have he:=congrArg (unliftChoice key O C i) h
  rw [unlift_lift,unlift_lift] at he
  exact Option.some.inj he

def liftAssignment (d:∀i,ActualWickPhysicalChoice key O C i):
    ∀i,FullChoice key O C i:=
  fun i=>liftChoice key O C i (d i)

theorem liftAssignment_injective:
    Function.Injective (liftAssignment key O C):=by
  intro a b h
  funext i
  exact liftChoice_injective key O C i (congrFun h i)

/-- Exact accept/send split weight preserved under the full physical lift.
Only the target index type changes; u and h scalars are the same. -/
theorem fullChoicePrice_lift
    (i:Fin n)(wo:OpenOccurrence key O i→ℝ)
    (wp:∀k:K,C.Path (key i) k→ℝ)(h u:ℝ)
    (d:ActualWickPhysicalChoice key O C i):
    actualPathChoiceWeight wo (fun j p=>wp (key j) p) h d *
      actualPathAux851 u (actualPathChoiceKey d) =
    actualPathChoiceWeight wo wp h (liftChoice key O C i d) *
      actualPathAux851 u (actualPathChoiceKey (liftChoice key O C i d)):=by
  rcases d with p|⟨p|p⟩ <;> rfl

/-- Full primitive physical target row pays every chosen-word recipient
without counting number of target subsets or chosen word labels. -/
theorem fullPhysicalChoiceRow
    (i:Fin n)(wo:OpenOccurrence key O i→ℝ)
    (wp:∀k:K,C.Path (key i) k→ℝ)(hh:0<h)(hb:0<b)
    (hopen:∑p,wo p≤s)(hpair:∑k:K,∑p,wp k p≤b):
    (∑d:FullChoice key O C i,
      actualPathChoiceWeight wo wp h d *
        actualPathAux851 (Real.sqrt b/h) (actualPathChoiceKey d)) ≤
      s+2*(Real.sqrt b/h):=by
  simpa [FullChoice] using actualGeneratedPathRow wo wp h b s hh hb hopen hpair

end Step17Source.Occupied.Marked.ActualRouteFullPhysicalChoiceLift432
```

Proofreading note for unlift_lift: dependent transport by equality of physical key may require explicit Sigma.ext proof rather than simp [hj]; use congrArg on sigma constructor after proving HEq by cases hj, proof irrelevance. Alternatively direct liftChoice_injective via nested Sum.inj, Sigma.mk.inj, key.injective on first index, then same path second index. Mathematical injection immediate. Use explicit `variable {h b s:ℝ}` in fullPhysicalChoiceRow if autoImplicit disabled. This leaf is direct source lift of original chosen route, not arbitrary target assignment. Every actual valid assignment injects into independent choices on the full signed key/path bank, with identical aux weight. Because validity gives equal number sends/accepts, strict earlier actualFullPathMatchingAggregate851 converts the original product to this split product exactly. Positive enlargement can then be attached to sender support by previous exact sender contraction theorem. No extra accept factor in actual value; no extra route vertices in old exponent divisor.
Before fullPhysicalChoiceRow sums, register existing actual PathMatrix finite dependent instances if not already imported: local instance (i j:K):Fintype (C.Path i j):=C.finite i j; local instance (i:K)(j:Out):Fintype (O.Path i j):=O.finite i j. The actual OpenOccurrence Fintype follows from its sigma over Out/path, as in prior ActualThreeListBranchPathAllOutput432. These are literal finite path subroster instances; countable completion later, no fake finite approximation identity.