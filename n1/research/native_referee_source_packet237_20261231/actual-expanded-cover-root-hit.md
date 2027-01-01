# Exact finite expanded-cover root-to-hit counting source

This is arithmetic leaf for actual sender-attached route bank of B1-actual-pre-route-sender-attached-support-and-stable-region-root-price-dec31. Given finite subroster of actual decorated factors (old literal selected occurrence plus outgoing primitive route choices), each has actual sender-attached support, expanded cover n̂, original physical root and deterministic absolute price. The true periodic root ball contains every possible root of a factor of cover n hitting x and has polynomial count C_b(1+n)^4 (existing original cover geometry). Root-to-hit uses spare exp(σ n̂) and SUM over n, never old n alone or total lattice volume. Source-only Lean candidate; no replay since environment unavailable.

```lean
import Mathlib
noncomputable section
namespace Step17Source.Occupied.Marked.ActualExpandedCoverRootHit432
open scoped BigOperators
variable {A X:Type*}[DecidableEq A][DecidableEq X]
variable (bank:Finset A)(root:A→X)(supp:A→Finset X)(cover:A→ℕ)
variable (near:X→ℕ→Finset X)

def hit (x:X):Finset A:=bank.filter (fun a=>x∈supp a)
def bucket (x:X)(n:ℕ)(o:X):Finset A:=
  bank.filter (fun a=>cover a=n ∧ root a=o ∧ x∈supp a)
def rootBucket (o:X):Finset A:=bank.filter (fun a=>root a=o)

theorem bucket_cover (x:X)(N:ℕ)
    (hN:∀a∈bank,cover a≤N)
    (hNear:∀a∈bank,x∈supp a→root a∈near x (cover a)):
    hit bank supp x =
      (Finset.range (N+1)).biUnion (fun n=>(near x n).biUnion (bucket bank root supp cover x n)):=by
  classical
  ext a
  constructor
  · intro ha
    have h:=Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨cover a,Finset.mem_range.mpr (Nat.lt_succ_of_le (hN a h.1)),
      Finset.mem_biUnion.mpr ⟨root a,hNear a h.1 h.2,
        Finset.mem_filter.mpr ⟨h.1,rfl,rfl,h.2⟩⟩⟩
  · intro ha
    obtain ⟨n,_,hn⟩:=Finset.mem_biUnion.mp ha
    obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hn
    have h:=Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨h.1,h.2.2.2⟩

theorem bucket_root_subset (x:X)(n:ℕ)(o:X):
    bucket bank root supp cover x n o ⊆ rootBucket bank root o:=by
  intro a ha
  have h:=Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨h.1,h.2.2.1⟩

theorem bucket_distinct_root (x:X)(n:ℕ)(o o':X)(hne:o≠o'):
    Disjoint (bucket bank root supp cover x n o) (bucket bank root supp cover x n o'):=by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hne ((Finset.mem_filter.mp ha).2.2.1.symm.trans
    (Finset.mem_filter.mp hb).2.2.1)

theorem bucket_distinct_cover (x:X)(n m:ℕ)(hne:n≠m):
    Disjoint ((near x n).biUnion (bucket bank root supp cover x n))
      ((near x m).biUnion (bucket bank root supp cover x m)):=by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp ha
  obtain ⟨o',_,ho'⟩:=Finset.mem_biUnion.mp hb
  exact hne ((Finset.mem_filter.mp ho).2.1.symm.trans
    (Finset.mem_filter.mp ho').2.1)

/-- Exact finite disjoint regroup; count every decorated occurrence once. -/
theorem hit_sum_regroup {R:Type*}[AddCommMonoid R]
    (price:A→R)(x:X)(N:ℕ)
    (hN:∀a∈bank,cover a≤N)
    (hNear:∀a∈bank,x∈supp a→root a∈near x (cover a)):
    (∑a∈hit bank supp x,price a)=
      ∑n∈Finset.range (N+1),∑o∈near x n,∑a∈bucket bank root supp cover x n o,price a:=by
  classical
  rw [bucket_cover bank root supp cover near x N hN hNear]
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_biUnion
    intro o _ o' _ hne
    exact bucket_distinct_root bank root supp cover x n o o' hne
  · intro n _ m _ hne
    exact bucket_distinct_cover bank root supp cover near x n m hne

/-- Actual root norm plus explicit cover-size loss. No uniform C_d over
changing charts is required; price is the deterministic per-entry
envelope for this true decorated bank, already integrated scalar bounds. -/
theorem actualExpandedRootToHitCover
    (price:A→ℝ)(x:X)(N:ℕ)(σ σ' H:ℝ)
    (hp:∀a∈bank,0≤price a)
    (hN:∀a∈bank,cover a≤N)
    (hNear:∀a∈bank,x∈supp a→root a∈near x (cover a))
    (hRoot:∀o,∑a∈rootBucket bank root o,price a*Real.exp (σ*(cover a:ℝ))≤H):
    (∑a∈hit bank supp x,price a*Real.exp (σ'*(cover a:ℝ)))≤
      ∑n∈Finset.range (N+1),∑o∈near x n,Real.exp (-(σ-σ')*(n:ℝ))*H:=by
  classical
  rw [hit_sum_regroup bank root supp cover near _ x N hN hNear]
  apply Finset.sum_le_sum
  intro n _
  apply Finset.sum_le_sum
  intro o _
  calc
    _=∑a∈bucket bank root supp cover x n o,
      Real.exp (-(σ-σ')*(n:ℝ))*(price a*Real.exp (σ*(cover a:ℝ))) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hc:cover a=n:=(Finset.mem_filter.mp ha).2.1
      rw [hc]
      calc
        price a*Real.exp (σ'*(n:ℝ))
          =price a*Real.exp (-(σ-σ')*(n:ℝ)+σ*(n:ℝ)) := by
            congr 2; ring
        _=_:=by rw [Real.exp_add]; ring
    _=Real.exp (-(σ-σ')*(n:ℝ)) *
        (∑a∈bucket bank root supp cover x n o,price a*Real.exp (σ*(cover a:ℝ))) := by
      rw [Finset.mul_sum]
    _≤Real.exp (-(σ-σ')*(n:ℝ))*H := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine le_trans ?_ (hRoot o)
      apply Finset.sum_le_sum_of_subset_of_nonneg (bucket_root_subset bank root supp cover x n o)
      intro a ha _
      exact mul_nonneg (hp a (Finset.mem_filter.mp ha).1) (Real.exp_nonneg _)

/-- Original periodic ball counting converts the inner root sum to a
polynomial in the ACTUAL expanded cover, then geometric slack. -/
theorem actualExpandedRootToHitBall
    (price:A→ℝ)(x:X)(N:ℕ)(σ σ' H Cb:ℝ)
    (hH:0≤H)(hp:∀a∈bank,0≤price a)
    (hN:∀a∈bank,cover a≤N)
    (hNear:∀a∈bank,x∈supp a→root a∈near x (cover a))
    (hRoot:∀o,∑a∈rootBucket bank root o,price a*Real.exp (σ*(cover a:ℝ))≤H)
    (hBall:∀n,(near x n).card≤Cb*(1+(n:ℝ))^4):
    (∑a∈hit bank supp x,price a*Real.exp (σ'*(cover a:ℝ)))≤
      ∑n∈Finset.range (N+1),
        Cb*(1+(n:ℝ))^4 * (Real.exp (-(σ-σ')*(n:ℝ))*H):=by
  refine (actualExpandedRootToHitCover bank root supp cover near price x N σ σ' H
    hp hN hNear hRoot).trans ?_
  apply Finset.sum_le_sum
  intro n _
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hBall n) (mul_nonneg (Real.exp_nonneg _) hH)

end Step17Source.Occupied.Marked.ActualExpandedCoverRootHit432
```

For actual original specialization choose A the literal finite selected/decorated subroster, root actual input anchor, cover n̂ expanded support cover from Components(2) with all outgoing path read hulls, supp=sender-attached enlarged X from exact previous graph contraction. near(x,n) is original physical periodic ball radius C b(1+n), with finite counting C_b(1+n)^4 from actual four-dimensional cube/lift bound. Actual previous prepared root norm supplies hRoot after deterministic path row & seed allocation, no global volume. For σ>σ' sum_n (1+n)^4 exp[−(σ−σ')n] converges, so uniform in cutoff N. Each child hit at a parent uses true |Xhat_parent|≤C_b n̂_parent (cover union) times this hit; spare e^{-σ n̂} n̂^d≤d!σ^-d. Original rooted plane-tree factorial cancellation as preceding note. If hBall elaboration needs explicit cast `((near x n).card:ℝ)`, use it; no semantic change. Some currying/implicit lemma arguments may need adjustment on replay. Source not compiled.