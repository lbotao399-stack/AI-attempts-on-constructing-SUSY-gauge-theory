import ActualExplicitGlobalSlotIncidenceJan02
import OriginalActualWickSelectedFiberJan02
import Mathlib.Tactic

/-!
Source-only native candidate. Literal dependent physical path
restriction on one ordered numbered fiber. A selected send's target
belongs to the same fiber by the genuine graph incidence theorem.
Only the target Fin ordinal changes; the actual dependent physical
path type is unchanged because the physical key is composed with
the fiber embedding. No numeric path equivalence is invented.
No strict replay receipt for this dependency closure in this lane.
-/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualWickGeneratedBase851
open OriginalActualCompletePathMatrix948
noncomputable section

variable {K Out : Type} [Fintype K] [Fintype Out] [LinearOrder Out]
variable {n m : ℕ} (key : Fin n ↪ K) (e : Fin m ↪ Fin n)
variable (OP : PathMatrix K Out) (CP : PathMatrix K K)

abbrev ActualGlobalSelectedChoiceJan02 (i : Fin n) : Type :=
  SlotChoice (O:=fun j => OpenOccurrence key OP j)
    (P:=fun j k => CP.Path (key j) (key k)) i

abbrev ActualLocalSelectedChoiceJan02 (u : Fin m) : Type :=
  ActualGlobalSelectedChoiceJan02 (e.trans key) OP CP u

/-- Lift a local physical choice back to its exact original numbered
global choice. Actual physical input key and output target are
definitionally the same. A send keeps its literal target physical
key and path, replacing only the local Fin ordinal by e(v). -/
def actualSelectedFiberLiftChoiceJan02 (u : Fin m) :
    ActualLocalSelectedChoiceJan02 key e OP CP u →
    ActualGlobalSelectedChoiceJan02 key OP CP (e u)
  | .inl p => .inl p
  | .inr (.inl p) => .inr (.inl ⟨e p.1,p.2⟩)
  | .inr (.inr a) => .inr (.inr a)

theorem actualSelectedFiberLiftChoice_injectiveJan02 (u : Fin m) :
    Function.Injective (actualSelectedFiberLiftChoiceJan02 key e OP CP u) := by
  intro a b he
  rcases a with p | ⟨⟨i,p⟩|p⟩ <;>
    rcases b with q | ⟨⟨j,q⟩|q⟩ <;>
      simp only [actualSelectedFiberLiftChoiceJan02,Sum.inl.injEq,
        Sum.inr.injEq,reduceCtorEq] at he ⊢
  · exact he
  · obtain ⟨hidx,hpath⟩ := Sigma.mk.inj_iff.mp he
    have hij := e.injective hidx
    subst j
    exact Sigma.mk.inj_iff.mpr ⟨rfl,hpath⟩
  · exact he

variable (d : ActualPhysicalAssignment key OP CP)

/-- Exact internal-send premise: it is discharged on a true component
fiber by actualExplicitSelectedSendSameProjectedGraphJan02 and
the original fiber enumeration. Open and accept impose no new test. -/
def actualSelectedFiberClosedJan02 : Prop :=
  ∀ (u : Fin m) (j : Fin n) (p : CP.Path (key (e u)) (key j)),
    d (e u) = .inr (.inl ⟨j,p⟩) → ∃ v : Fin m,e v=j

theorem actualSelectedFiberLocalChoice_existsJan02
    (hc : actualSelectedFiberClosedJan02 key e OP CP d) (u : Fin m) :
    ∃ a : ActualLocalSelectedChoiceJan02 key e OP CP u,
      actualSelectedFiberLiftChoiceJan02 key e OP CP u a = d (e u) := by
  rcases hd : d (e u) with q | ⟨⟨j,p⟩|q⟩
  · exact ⟨.inl q,by rw [hd]; rfl⟩
  · obtain ⟨v,hv⟩ := hc u j p hd
    subst j
    exact ⟨.inr (.inl ⟨v,p⟩),by rw [hd]; rfl⟩
  · exact ⟨.inr (.inr q),by rw [hd]; rfl⟩

/-- The exact local physical dependent assignment. Choice is over
the uniquely liftable original occurrence, not over numeric
coefficients or a new target eligibility criterion. -/
def actualSelectedFiberRestrictionJan02
    (hc : actualSelectedFiberClosedJan02 key e OP CP d) :
    ActualPhysicalAssignment (e.trans key) OP CP :=
  fun u => Classical.choose
    (actualSelectedFiberLocalChoice_existsJan02 key e OP CP d hc u)

theorem actualSelectedFiberRestriction_roundtripJan02
    (hc : actualSelectedFiberClosedJan02 key e OP CP d) (u : Fin m) :
    actualSelectedFiberLiftChoiceJan02 key e OP CP u
      (actualSelectedFiberRestrictionJan02 key e OP CP d hc u) = d (e u) :=
  Classical.choose_spec (actualSelectedFiberLocalChoice_existsJan02 key e OP CP d hc u)

theorem actualSelectedFiberRestriction_uniqueJan02
    (hc : actualSelectedFiberClosedJan02 key e OP CP d)
    (v : ActualPhysicalAssignment (e.trans key) OP CP)
    (hv : ∀ u,actualSelectedFiberLiftChoiceJan02 key e OP CP u (v u)=d (e u)) :
    v = actualSelectedFiberRestrictionJan02 key e OP CP d hc := by
  funext u
  apply actualSelectedFiberLiftChoice_injectiveJan02 key e OP CP u
  exact (hv u).trans (actualSelectedFiberRestriction_roundtripJan02 key e OP CP d hc u).symm

/-! Exact all-fiber reassembly: the true sorted component enumeration
gives the literal bijection of the disjoint union of local Fin fibers
with the original global Fin word. The caller is responsible for
supplying this actual enumeration and internal-send graph proof. -/
structure ActualSelectedNumberedFiberPartitionJan02 (n : ℕ) (Γ : Type) where
  count : Γ → ℕ
  enumerate : (Σ c,Fin (count c)) ≃ Fin n

def actualSelectedFiberEmbeddingJan02 {Γ : Type}
    (P : ActualSelectedNumberedFiberPartitionJan02 n Γ) (c : Γ) :
    Fin (P.count c) ↪ Fin n where
  toFun u := P.enumerate ⟨c,u⟩
  inj' := by
    intro u v he
    have h := P.enumerate.injective he
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem actualSelectedFiberCastingDependentJan02 {A : Type*} (V : A → Type*)
    (f : ∀ a,V a) {x y : A} (h : x=y) : cast (congrArg V h) (f x) = f y := by
  subst y
  rfl

variable {Γ : Type} (P : ActualSelectedNumberedFiberPartitionJan02 n Γ)
local notation "emb" c => actualSelectedFiberEmbeddingJan02 P c

/-- The unique global original physical assignment reconstructed
from all local assignments, by the inverse of the actual numbered
fiber enumeration. No new Path atom or target is chosen here. -/
def actualSelectedFiberAssembleJan02
    (F : ∀ c, ActualPhysicalAssignment ((emb c).trans key) OP CP) :
    ActualPhysicalAssignment key OP CP :=
  fun i =>
    let q := P.enumerate.symm i
    cast (congrArg (ActualGlobalSelectedChoiceJan02 key OP CP)
      (P.enumerate.apply_symm_apply i))
      (actualSelectedFiberLiftChoiceJan02 key (emb q.1) OP CP q.2 (F q.1 q.2))

theorem actualSelectedFiberAssemble_atJan02
    (F : ∀ c, ActualPhysicalAssignment ((emb c).trans key) OP CP)
    (c : Γ) (u : Fin (P.count c)) :
    actualSelectedFiberAssembleJan02 key OP CP P F (emb c u) =
      actualSelectedFiberLiftChoiceJan02 key (emb c) OP CP u (F c u) := by
  unfold actualSelectedFiberAssembleJan02
  simp [actualSelectedFiberEmbeddingJan02]

/-- Global selected d restricts and reassembles exactly on the
literal actual numbered component fibers. -/
theorem actualSelectedFiberAssemble_restrictJan02
    (hc : ∀ c, actualSelectedFiberClosedJan02 key (emb c) OP CP d) :
    actualSelectedFiberAssembleJan02 key OP CP P
      (fun c => actualSelectedFiberRestrictionJan02 key (emb c) OP CP d (hc c)) = d := by
  funext i
  unfold actualSelectedFiberAssembleJan02
  let q := P.enumerate.symm i
  change cast (congrArg (ActualGlobalSelectedChoiceJan02 key OP CP)
    (P.enumerate.apply_symm_apply i))
      (actualSelectedFiberLiftChoiceJan02 key (emb q.1) OP CP q.2
        (actualSelectedFiberRestrictionJan02 key (emb q.1) OP CP d (hc q.1) q.2)) = d i
  rw [actualSelectedFiberRestriction_roundtripJan02]
  exact actualSelectedFiberCastingDependentJan02
    (ActualGlobalSelectedChoiceJan02 key OP CP) d (P.enumerate.apply_symm_apply i)

theorem actualSelectedFiberAssemble_closedJan02
    (F : ∀ c, ActualPhysicalAssignment ((emb c).trans key) OP CP) (c : Γ) :
    actualSelectedFiberClosedJan02 key (emb c) OP CP
      (actualSelectedFiberAssembleJan02 key OP CP P F) := by
  intro u j p hs
  rw [actualSelectedFiberAssemble_atJan02] at hs
  rcases hd : F c u with a | ⟨⟨v,q⟩|a⟩
  · simp [hd,actualSelectedFiberLiftChoiceJan02] at hs
  · simp only [hd,actualSelectedFiberLiftChoiceJan02,Sum.inr.injEq,Sum.inl.injEq] at hs
    exact ⟨v,(Sigma.mk.inj_iff.mp hs).1⟩
  · simp [hd,actualSelectedFiberLiftChoiceJan02] at hs

/-- The recovered global d and local assignments are unique in
both directions. The assembled global internal-send condition is
an exact separate graph incidence receiver, not a newly chosen
global support class. -/
theorem actualSelectedFiberRestriction_assembleJan02
    (F : ∀ c, ActualPhysicalAssignment ((emb c).trans key) OP CP)
    (hc : ∀ c, actualSelectedFiberClosedJan02 key (emb c) OP CP
      (actualSelectedFiberAssembleJan02 key OP CP P F)) (c : Γ) :
    actualSelectedFiberRestrictionJan02 key (emb c) OP CP
      (actualSelectedFiberAssembleJan02 key OP CP P F) (hc c) = F c := by
  symm
  apply actualSelectedFiberRestriction_uniqueJan02
  intro u
  exact (actualSelectedFiberAssemble_atJan02 key OP CP P F c u).symm

#print axioms Step17Source.Occupied.Marked.actualSelectedFiberLiftChoice_injectiveJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFiberLocalChoice_existsJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFiberRestriction_roundtripJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFiberRestriction_uniqueJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFiberAssemble_atJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFiberAssemble_restrictJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFiberAssemble_closedJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFiberRestriction_assembleJan02
end
end Step17Source.Occupied.Marked
