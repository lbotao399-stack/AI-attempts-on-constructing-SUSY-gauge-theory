import TargetBareSeeds.Path

/-! Finitely many signed words suffice for each input polynomial, uniformly in the cutoff, period and fitted seed. The enumeration may be shared with its time reflection. -/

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
open TargetBareDifferences (part prepare depth jets)

def piece (v : Bare) (s : Path) := part s (prepare depth v)

def live (v : Bare) : Finset Path :=
  (TargetBareDifferences.part_finite (prepare depth v)).toFinset

theorem active (v : Bare) (s : Path) : s ∈ live v ↔ piece v s ≠ 0 :=
  Set.Finite.mem_toFinset _

def packed (v : Bare) (σ : Equiv.Perm Path) (l : Finset Path) : Bare :=
  ∑ s ∈ l, code (σ s) (piece v (σ s))

theorem pieces_eq (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds)
    (m n : ℕ) (v : Bare) (σ : Equiv.Perm Path) (l : Finset Path)
    (cover : ∀ s ∈ live v, σ.symm s ∈ l) :
    family p N F m n v = family p N F m n (packed v σ l) := by
  let G := jets (N m n / (2 * p m) : ℝ) (TargetBareClover.orbit (F m n))
  change ∑ᶠ s, G s (piece v s) = _
  have hsub : Function.support (fun s => G s (piece v s)) ⊆ ↑(l.map σ.toEmbedding) := by
    intro s hs
    have hn : piece v s ≠ 0 := by
      intro he
      exact hs (by simp only [he,map_zero])
    exact Finset.mem_map.mpr ⟨σ.symm s,cover s ((active _ _).mpr hn),σ.apply_symm_apply s⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_map,packed,map_sum]
  exact Finset.sum_congr rfl fun s _ => (family_path p N F m n _ _).symm

def roster (ι : Bare →ₗ[ℂ] X.R) (v : Bare) (σ : Equiv.Perm Path) (l : Finset Path) :
    List (Term X.R) := l.toList.map fun s => (ι (piece v (σ s)),σ s)

theorem singleton_flat {A B : Type*} (l : List A) (f : A → B) :
    (l.flatMap fun s => [f s]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a b ih => rw [List.flatMap_cons,ih,List.singleton_append,List.map_cons]

theorem packed_column (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (β : ℕ → ℕ → ℝ)
    (v : Bare) (σ : Equiv.Perm Path) (l : Finset Path) (cover : ∀ s ∈ live v, σ.symm s ∈ l) :
    Column Y c β m (embedSeed h k) (κ v) (roster ι v σ l) := by
  have H := Column.sum l.toList (fun s => κ (code (σ s) (piece v (σ s))))
    (fun s => [(ι (piece v (σ s)),σ s)]) hc
    (fun s => coded_column h k hc hp hN β _ _)
  have e : (l.toList.map fun s => κ (code (σ s) (piece v (σ s)))).sum =
      κ (packed v σ l) := by rw [Finset.sum_map_toList,packed,map_sum]
  rw [e] at H
  have t : Column Y c β m (embedSeed h k) (κ (packed v σ l)) (roster ι v σ l) := by
    rw [singleton_flat l.toList (fun s => (ι (piece v (σ s)),σ s))] at H
    exact H
  exact t.congr fun n u w f => same_field k c β m n (pieces_eq p N F m n v σ l cover) u w f

end
end TargetBareSeeds

#print axioms TargetBareSeeds.piece
#print axioms TargetBareSeeds.live
#print axioms TargetBareSeeds.active
#print axioms TargetBareSeeds.packed
#print axioms TargetBareSeeds.pieces_eq
#print axioms TargetBareSeeds.roster
#print axioms TargetBareSeeds.singleton_flat
#print axioms TargetBareSeeds.packed_column
