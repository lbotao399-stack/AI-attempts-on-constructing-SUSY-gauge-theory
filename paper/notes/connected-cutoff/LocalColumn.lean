import PairedColumn
import WordLocal

/-! # Distinct-site physical columns controlled by their bilinear subsets

Each term in the shear expansion chooses one chiral colour doublet
per site. Restrict the diagonal bound to these choices before using
the open-spin estimate. The final hypothesis involves only physical
bilinears with no colour, contact or repeated site.
-/
set_option maxRecDepth 4500
set_option maxHeartbeats 400000
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section

variable {N : ℕ+} {j : ℕ} {d B : ℝ}
    (cut : Lattice N) (U : GaugeField N) (hu : Regular U) (V : GaugeField (N*2))
    (hd : 0 < d) (x : Fin j → Lattice N) (hx : Function.Injective x)
    (l : Fin j → Field) (Z : Matrix Field Field ℂ) (hB : 0 ≤ B)
    (hc : ∀ u : List (Lattice N × Bool), (u.map Prod.fst).Nodup →
      (∀ p ∈ u, p.1 ∈ Set.range x) →
      (d^2/2)^u.length * ‖amplitude cut U
        ((u.map fun p => latticeField p.1 V (.bilinear p.2)).prod)‖ ≤ B)
include hu hx hB hc

theorem local_column_word (z : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))
    (hp : ((z.map fun p => p.1.1) ++ w.map Prod.fst).Perm (List.ofFn x)) :
    d^(2*z.length+w.length) * ‖pairedReading cut U z (word w)‖ ≤ Real.sqrt w.length.factorial * B := by
  let v := z ++ w.map spinColour
  have he : (v.map fun p => p.1.1).Perm (List.ofFn x) := by
    rw [show v = z ++ w.map spinColour from rfl,List.map_append,List.map_map]
    exact hp
  have hv := he.nodup_iff.mpr (List.nodup_ofFn_ofInjective hx)
  refine local_spin_bound cut U v hu V hv d B hB ?_ z w
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
  intro u hs
  have hn : ((u.map Prod.fst).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact (hs.map _).nodup hv
  have hr : ∀ p ∈ u.map Prod.fst, p.1 ∈ Set.range x := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact List.mem_ofFn.mp (he.mem_iff.mp (List.mem_map.mpr ⟨q,hs.subset hq,rfl⟩))
  simpa only [List.length_map,List.map_map,Function.comp_def,localBilinears] using
    hc (u.map Prod.fst) hn hr

include hd

theorem local_column_bound :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * (Real.sqrt j.factorial * B) := by
  refine paired_column_uniform cut U hu V hd x hx l Z (cost:=fun k => Real.sqrt k.factorial * B)
    (local_column_word cut U hu V x hx hB hc) (by positivity) fun m _ => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.factorial_le (pairedDegree_le m)))) hB

theorem local_column_bound_parity
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt (∑ i, pairedDegree (l i)).factorial * B) := by
  exact paired_column_parity cut U hu V hd x hx l Z (cost:=fun k => Real.sqrt k.factorial * B)
    (local_column_word cut U hu V x hx hB hc) (by positivity) hZ

end
end Paper.Occupied
