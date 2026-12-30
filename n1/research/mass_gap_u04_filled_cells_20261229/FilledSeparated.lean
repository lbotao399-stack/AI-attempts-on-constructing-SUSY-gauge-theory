import XuGap.FilledConstruct

/-!
# Separated single labels, full singleton subtraction

At terminal level zero no lower scalar is pending. With one label
per group and the full scalar removed, only the terminal singletons,
the terminal mixed terms and the newly extracted mixed scalars enter.
-/

noncomputable section
open Real
open scoped Classical
namespace XuGap.Filled

variable {ι H : Type} [NormedAddCommGroup H]
    {S : Scale} {B : Data} {P : Plan S B} {k cells N : ℕ}
    {s : Finset ι} {x : ι → Entry (Fin k)}
    {Z : Geometry S B.G} {D : ℕ → Sheet (Fin k)}

theorem singleton_reading (h : Sources Z P.O D N B.C)
    (ht : B.t = 0) (hm : B.M = 0) (hp : 1 ≤ S.p)
    (a : Finset ι) (mix : ℕ → Finset ι)
    (hc : s ⊆ a ∪ (Finset.range (N+1)).biUnion mix)
    (hd : ∀ i ∈ a, (x i).labels.card = 1)
    (hs : Tickets a x (D 0) (D 0).localSet (cells * B.v * exp (4*S.d 0)))
    (hx : ∀ l ≤ N, Tickets (mix l) x (D l) (D l).crossSet (cells * B.v * exp (4*S.d l)))
    {v : Finset ι → ℂ} (hv : OrderedActions H s x 1 (exp (cells * B.u)) v) :
    Reading P k cells N 1 (∑ t ∈ s.powerset, v t) := by
  have A : Account P D N cells s x := by
    refine ⟨∅,a,mix,?_,?_,?_,?_,hx⟩
    · simpa using hc
    · simp [hm]
    · intro i hi
      rw [hd _ hi, Nat.cast_one]
      exact hp
    · rw [ht]
      exact hs
  exact (h.read A zero_le_one hv).read

#print axioms XuGap.Filled.singleton_reading

end XuGap.Filled
