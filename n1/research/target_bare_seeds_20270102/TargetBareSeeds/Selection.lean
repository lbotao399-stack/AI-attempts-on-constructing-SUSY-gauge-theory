import TargetBareSeeds.Batch

/-! One auxiliary observable per word is the sum of its seed observables. The choice is made before a comparison tolerance or a list of pairs is given. -/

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
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
def sumPast (P : X.WordComparison c β m) (t n : ℕ)
    (l : List (Word X.R)) : Obs (N m n) :=
  fun U => ∑ i : Fin l.length, P.W t n (l.get i) U

def seedGram (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (l s : List (Word X.R)) : ℂ :=
  ∑ i : Fin l.length, ∑ j : Fin s.length, X.value c β m n (starred X (l.get i) ++ s.get j)

theorem select_once (P : X.WordComparison c β m) (hc : IsCutoff c)
    {a : ℕ} (l : Fin a → List (Word X.R))
    (hl : ∀ i, ∀ j : Fin (l i).length, placed (p m) ((l i).get j))
    {ε : ℝ} (he : 0 < ε) :
    ∃ t, ∀ᶠ n in atTop, 0 ≤ P.u t n ∧ (∀ i, InPast (sumPast P t n (l i))) ∧
      ∀ θ, IsMirror θ → ∀ i j,
        ‖seedGram X c β m n (l i) (l j) -
          bracket (P.β' t n) c (P.u t n) (P.M t n) θ (sumPast P t n (l i))
            (sumPast P t n (l j))‖ ≤ ε / 2 := by
  let len (i : Fin a) := (l i).length
  have cap (i : Fin a) : (l i).length ≤ ∑ j, len j :=
    Finset.single_le_sum (f := len) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨δ,hd,d⟩ := tolerance he (∑ i, len i)
  obtain ⟨t,H⟩ := batch (I := Σ i, Fin (l i).length) P
    (fun z => (l z.1).get z.2) (fun z => hl z.1 z.2) hd
  refine ⟨t,?_⟩
  filter_upwards [H] with n hn
  have past (i : Fin a) (j : Fin (l i).length) :
      InPast (P.W t n ((l i).get j)) := hn.2.1 ⟨i,j⟩
  refine ⟨hn.1,fun i => Step05.InPast.sum (past i),fun θ hθ i j => ?_⟩
  unfold sumPast
  rw [bracket_rectangle _ _ _ hc hθ (past i) (past j)]
  exact (finite_error (fun r s => X.value c β m n (starred X ((l i).get r) ++ (l j).get s))
    (fun r s => bracket (P.β' t n) c (P.u t n) (P.M t n) θ
      (P.W t n ((l i).get r)) (P.W t n ((l j).get s)))
    (fun r s => hn.2.2 θ hθ ⟨i,r⟩ ⟨j,s⟩)).trans (d _ _ (cap i) (cap j))

end
end TargetBareSeeds

#print axioms TargetBareSeeds.sumPast
#print axioms TargetBareSeeds.seedGram
#print axioms TargetBareSeeds.select_once
