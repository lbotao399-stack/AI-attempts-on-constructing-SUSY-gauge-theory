import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Literal supports of the square-zero variables of Expansion (18),
after the actual cluster merge. The physical label set and the
auxiliary even τ-set are kept separate. This proves the outer-set
remark and the cluster-wise three alternatives used at Energy (12).
Signs of odd labels do not change the support of a nonzero term;
the separate packing identity and analytic bounds are not asserted. -/
namespace XuGap
variable {Label Group : Type} [DecidableEq Label] [DecidableEq Group]

structure MixedMonomial944 (Label Group : Type) where
  labels : Finset Label
  tau : Finset Group

def MixedMonomial944.compat (a b : MixedMonomial944 Label Group) : Prop :=
  Disjoint a.labels b.labels ∧ Disjoint a.tau b.tau

def MixedMonomial944.product (a b : MixedMonomial944 Label Group) :
    MixedMonomial944 Label Group := ⟨a.labels ∪ b.labels,a.tau ∪ b.tau⟩

def MixedMonomial944.groups (g : Label → Group) (a : MixedMonomial944 Label Group) :=
  a.labels.image g

theorem mixedOuterProduct944 (g : Label → Group)
    (a b : MixedMonomial944 Label Group) (h : 2≤(a.groups g).card) :
    2≤((a.product b).groups g).card := by
  apply h.trans
  apply Finset.card_le_card
  intro x hx
  simp only [MixedMonomial944.groups, MixedMonomial944.product,
    Finset.mem_image] at *
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,Finset.mem_union_left _ hy,rfl⟩

omit [DecidableEq Label] in
/-- A nonzero product preserves every outer label's group witness
even after merging, since the merge changes only the auxiliary τ
name and never the underlying physical label set. -/
theorem mixedOuterRetag944 (g : Label → Group)
    (a b : MixedMonomial944 Label Group) (hLabels : a.labels=b.labels)
    (h : 2≤(a.groups g).card) : 2≤(b.groups g).card := by
  simpa [MixedMonomial944.groups, ← hLabels] using h

/-- σ for a proper nonempty subset includes one τ; ζ for all
physical labels needs no τ. -/
def mixedClusterToken944 (c:Group) (U S:Finset Label) :
    MixedMonomial944 Label Group := ⟨S,if S=U then ∅ else {c}⟩

omit [DecidableEq Group] in
theorem mixedClusterAtMostOneToken944 (c:Group) (U S T:Finset Label)
    (hS:S⊆U) (hT:T⊆U) (hSn:S.Nonempty) (hTn:T.Nonempty) :
    ¬(mixedClusterToken944 c U S).compat (mixedClusterToken944 c U T) := by
  intro h
  rcases h with ⟨hl,ht⟩
  by_cases hs:S=U
  · subst S
    rcases hTn with ⟨x,hx⟩
    exact (Finset.disjoint_left.mp hl) (hT hx) hx
  by_cases ht':T=U
  · subst T
    rcases hSn with ⟨x,hx⟩
    exact (Finset.disjoint_left.mp hl) hx (hS hx)
  simp [mixedClusterToken944,hs,ht'] at ht

/-- After choosing a single token, the surviving ordinary labels
are exactly its complement if the final coefficient has all labels.
This is the literal value rule, not a replacement label list. -/
theorem mixedClusterOrdinaryComplement944 (c:Group) (U S R:Finset Label)
    (hR:R⊆U)
    (hCompat:(mixedClusterToken944 c U S).compat ⟨R,∅⟩)
    (hFull:((mixedClusterToken944 c U S).product ⟨R,∅⟩).labels=U) :
    R=U\S := by
  ext x
  simp only [Finset.mem_sdiff]
  have hdis:Disjoint S R := hCompat.1
  change S∪R=U at hFull
  constructor
  · intro hx
    exact ⟨hR hx, fun hs => (Finset.disjoint_left.mp hdis) hs hx⟩
  · rintro ⟨hx,hs⟩
    rw [←hFull] at hx
    exact (Finset.mem_union.mp hx).resolve_left hs

#print axioms mixedOuterProduct944
#print axioms mixedOuterRetag944
#print axioms mixedClusterAtMostOneToken944
#print axioms mixedClusterOrdinaryComplement944
end XuGap
