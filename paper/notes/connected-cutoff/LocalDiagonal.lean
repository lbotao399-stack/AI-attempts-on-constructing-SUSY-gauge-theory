import WordLocal
import ChiralLaw

/-! # A finite family of physical diagonals on the insertion sites

Keep at most one of the two chiralities per site. All products in this
family, including the empty product, have nonnegative amplitude.
-/
namespace Paper.Occupied
open MeasureTheory Reflection
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} {j : ℕ} (x : Fin j → Lattice N) (d : ℝ)

def bilinearSublists : Finset (List (Lattice N × Bool)) :=
  (((List.ofFn x).flatMap fun y => [(y,false),(y,true)]).sublists.toFinset).filter
    fun u => (u.map Prod.fst).Nodup

def diagonalProduct (u : List (Lattice N × Bool)) (V : GaugeField (N*2)) : Grassmann N :=
  (u.map fun p => latticeField p.1 V (.bilinear p.2)).prod

theorem diagonalProduct_tame (u : List (Lattice N × Bool)) :
    Tame (diagonalProduct u) := by
  induction u with
  | nil => exact tame_const (1 : Grassmann N)
  | cons p u ih => exact Tame.mul (latticeField_tame p.1 (.bilinear p.2)) ih

theorem diagonalProduct_nonneg (cut : Lattice N) (U : GaugeField N) (hu : Regular U)
    (u : List (Lattice N × Bool)) (hd : (u.map Prod.fst).Nodup) (V : GaugeField (N*2)) :
    0 ≤ amplitude cut U (diagonalProduct u V) := by
  have hi : Function.Injective (fun i => (u.get i).1) := by
    apply List.nodup_ofFn.mp
    change (List.ofFn (Prod.fst ∘ u.get)).Nodup
    rw [← List.map_ofFn,List.ofFn_get]
    exact hd
  have h := separated_amplitude_nonneg cut U hu V u.get hi
  unfold diagonalProduct
  rw [← List.ofFn_get u,List.map_ofFn]
  exact h

theorem diagonalProduct_perm {u v : List (Lattice N × Bool)} (he : u.Perm v)
    (V : GaugeField (N*2)) :
    diagonalProduct u V = diagonalProduct v V := by
  apply (he.map (fun p => latticeField p.1 V (.bilinear p.2))).prod_eq'
  clear he
  induction u with
  | nil => simp
  | cons p u ih =>
    rw [List.map_cons,List.pairwise_cons]
    exact ⟨fun y _ => (physical_bilinear_commute _ _ _ y).symm,ih⟩

theorem bilinearSublists_cover (u : List (Lattice N × Bool)) (hd : (u.map Prod.fst).Nodup)
    (hu : ∀ p ∈ u, p.1 ∈ Set.range x) :
    ∃ t ∈ bilinearSublists x, t.Perm u := by
  have hs : u ⊆ (List.ofFn x).flatMap (fun y => [(y,false),(y,true)]) := by
    intro p hp
    obtain ⟨y,b⟩ := p
    obtain ⟨i,hi⟩ := hu (y,b) hp
    refine List.mem_flatMap.mpr ⟨y,List.mem_ofFn.mpr ⟨i,hi⟩,?_⟩
    cases b <;> simp
  obtain ⟨t,he,ht⟩ := List.subperm_of_subset hd.of_map hs
  exact ⟨t,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr ht),
    (he.map Prod.fst).nodup_iff.mpr hd⟩,he⟩

def diagonalSum (x : Fin j → Lattice N) (d : ℝ)
    (F : (GaugeField (N*2) → Grassmann N) → ℂ) : ℝ :=
  ∑ u ∈ bilinearSublists x, (d^2/2)^u.length * ‖F (diagonalProduct u)‖

theorem diagonalSum_nonneg (F : (GaugeField (N*2) → Grassmann N) → ℂ) :
    0 ≤ diagonalSum x d F := by
  unfold diagonalSum
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem diagonalSum_bound (cut : Lattice N) (U : GaugeField N) (V : GaugeField (N*2))
    (u : List (Lattice N × Bool)) (hd : (u.map Prod.fst).Nodup)
    (hu : ∀ p ∈ u, p.1 ∈ Set.range x) :
    (d^2/2)^u.length * ‖amplitude cut U (diagonalProduct u V)‖ ≤
      diagonalSum x d (fun O => amplitude cut U (O V)) := by
  obtain ⟨t,ht,he⟩ := bilinearSublists_cover x u hd hu
  rw [← he.length_eq,← diagonalProduct_perm he]
  exact Finset.single_le_sum (f:=fun u => (d^2/2)^u.length *
    ‖amplitude cut U (diagonalProduct u V)‖) (fun _ _ => by positivity) ht

end
end Paper.Occupied
