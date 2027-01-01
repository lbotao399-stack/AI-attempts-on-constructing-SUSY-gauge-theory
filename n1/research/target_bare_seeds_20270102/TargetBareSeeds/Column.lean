import TargetBareSeeds.Sign

/-! Replacing one arbitrary label by a finite list of undifferentiated measurements. Bounds are needed only with the seed in the chosen position. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable {m : ℕ} {u w : Word Y.R} {f : Test} {V : Type} {E : V → Y.R}
  {r t : Y.R} {L M : List (Term V)}
def sumSlot (T : Word Y.R → ℂ) (E : V → Y.R) (u w : Word Y.R) (L : List (Term V))
    (f : Test) : ℂ :=
  ((actions L f).map fun e => T (u ++ (E e.1,e.2) :: w)).sum

def Column (Y : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ)
    (E : V → Y.R) (r : Y.R) (L : List (Term V)) : Prop :=
  ∀ (u w : Word Y.R), (∀ x, positionBound Y c β m u w (E x)) →
    ∀ f, Separate (p m) (u ++ (r,f) :: w) →
      close (fun n => Y.value c β m n (u ++ (r,f) :: w))
        (fun n => sumSlot (Y := Y) (Y.value c β m n) E u w L f)

theorem Column.bound (s : Column Y c β m E r L) (b : ∀ x, positionBound Y c β m u w (E x)) :
    positionBound Y c β m u w r := by
  intro f hp
  apply (s u w b f hp).bound
  refine bounded.sum (actions L f) (fun e n => Y.value c β m n (u ++ (E e.1,e.2) :: w)) ?_
  exact fun e he => b e.1 _ (shrink hp (seed_support he))

theorem simple (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ) (E : V → Y.R) (x : V) :
    Column Y c β m E (E x) [(x,[])] := by
  intro u w _ f _
  simp only [sumSlot,at_seed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact close.refl _

theorem Column.congr (s : Column Y c β m E r L)
    (e : ∀ n (u w : Word Y.R) f,
      Y.value c β m n (u ++ (t,f) :: w) = Y.value c β m n (u ++ (r,f) :: w)) :
    Column Y c β m E t L := by
  intro u w b f hs
  exact (close.eq (fun n => e n u w f)).trans
    (s u w b f (TargetBareTransport.insert hs r))

theorem Column.add (s : Column Y c β m E r L) (z : Column Y c β m E t M)
    (hc : IsCutoff c) : Column Y c β m E (r+t) (L++M) := by
  intro u w b f hs
  have h := (s _ _ b _ (TargetBareTransport.insert hs r)).add
    (z _ _ b _ (TargetBareTransport.insert hs t))
  apply close.trans _ (h.trans _)
  · apply close.eq
    intro n
    obtain ⟨P,e⟩ := row_linear hc β n hs
    simp only [Pi.add_apply,e,map_add]
  · apply close.eq
    intro n
    simp only [Pi.add_apply,sumSlot,actions,List.map_append,List.sum_append]

theorem Column.zero (hc : IsCutoff c) (m : ℕ) (β : ℕ → ℕ → ℝ) (E : V → Y.R) :
    Column Y c β m E 0 [] := by
  intro u w _ f hs
  apply close.eq
  intro n
  obtain ⟨P,e⟩ := row_linear hc β n hs
  rw [e,map_zero]
  rfl

theorem Column.sum {I : Type} (l : List I) (r : I → Y.R) (L : I → List (Term V))
    (hc : IsCutoff c) (s : ∀ i, Column Y c β m E (r i) (L i)) :
    Column Y c β m E (l.map r).sum (l.flatMap L) := by
  induction l with
  | nil => exact Column.zero hc m β E
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons]
    exact (s a).add ih hc

end
end TargetBareSeeds

#print axioms TargetBareSeeds.sumSlot
#print axioms TargetBareSeeds.Column
#print axioms TargetBareSeeds.Column.bound
#print axioms TargetBareSeeds.simple
#print axioms TargetBareSeeds.Column.congr
#print axioms TargetBareSeeds.Column.add
#print axioms TargetBareSeeds.Column.zero
#print axioms TargetBareSeeds.Column.sum
