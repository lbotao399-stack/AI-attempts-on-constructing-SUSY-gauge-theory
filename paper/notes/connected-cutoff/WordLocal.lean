import WordBound
import PairDiagonal
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sublists

/-! # Local diagonal bounds on distinct physical sites

A list specifies one chiral colour at each available site. No sources on
the rest of the lattice enter the estimate. -/
namespace Paper.Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (v : List ((Lattice N × Bool) × Fin 3))

def localBilinears (V : GaugeField (N*2)) : Grassmann N :=
  (v.map fun p => latticeField p.1.1 V (.bilinear p.1.2)).prod

theorem localBilinears_positive (hu : Regular U) (V : GaugeField (N*2))
    (hd : (v.map fun p => p.1.1).Nodup) :
    0 ≤ amplitude cut U (localBilinears v V) ∧
      ‖pairedReading cut U v 1‖ ≤ ‖amplitude cut U (localBilinears v V)‖ / (2:ℝ)^v.length := by
  let f : Fin v.length → Lattice N × Bool := fun i => (v.get i).1
  let g : Fin v.length → Fin 3 := fun i => (v.get i).2
  have hi : Function.Injective (fun i => (f i).1) := by
    apply List.nodup_ofFn.mp
    change (List.ofFn ((fun p : (Lattice N × Bool) × Fin 3 => p.1.1) ∘ v.get)).Nodup
    rw [← List.map_ofFn,List.ofFn_get]
    exact hd
  have e : (List.ofFn fun i => latticeField (f i).1 V (.bilinear (f i).2)).prod =
      localBilinears v V := by
    unfold localBilinears
    conv_rhs => rw [← List.ofFn_get v,List.map_ofFn]
    rfl
  have e' : (List.ofFn fun i => colourPair (f i,g i)).prod = (v.map colourPair).prod := by
    conv_rhs => rw [← List.ofFn_get v,List.map_ofFn]
    rfl
  have hn := separated_amplitude_nonneg cut U hu V f hi
  have hh := (colour_product_le_amplitude cut U hu V f g hi).2
  rw [e] at hn
  rw [e,e'] at hh
  refine ⟨hn,?_⟩
  have hp := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (colour_product_nonneg cut U hu v))
  rw [Complex.ofReal_re] at hp
  rw [pairedReading_eq,mul_one,← hp]
  exact hh.trans (div_le_div_of_nonneg_right (Complex.re_le_norm _) (by positivity))

theorem pairedReading_perm {u : List ((Lattice N × Bool) × Fin 3)} (he : u.Perm v) :
    pairedReading cut U u 1 = pairedReading cut U v 1 := by
  have hc : (u.map colourPair).prod = (v.map colourPair).prod := by
    apply (he.map colourPair).prod_eq'
    clear he
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ih⟩
      intro y hy
      exact (colourPair_commute x y).symm
  rw [pairedReading_eq,pairedReading_eq,hc]

private theorem local_weight (d : ℝ)
    (s : List ((Lattice N × Bool) × Fin 3)) (h : v ⊆ s) :
    pairWeight (fun p => if p ∈ s then d else 0) v = d^(2*v.length) := by
  have he : (v.map fun p => if p ∈ s then d else 0) = v.map (fun _ => d) :=
    List.map_congr_left fun _ hp => if_pos (h hp)
  rw [pairWeight,he,List.map_const',List.prod_replicate,← pow_mul,Nat.mul_comm v.length]

theorem local_pair_bound (hu : Regular U) (V : GaugeField (N*2))
    (hd : (v.map fun p => p.1.1).Nodup) (d B : ℝ) (hb : 0 ≤ B)
    (hc : ∀ u, u.Sublist v → (d^2 / 2)^u.length * ‖amplitude cut U (localBilinears u V)‖ ≤ B)
    (z : List ((Lattice N × Bool) × Fin 3)) :
    pairWeight (fun p => if p ∈ v then d else 0) z * ‖pairedReading cut U z 1‖ ≤ B := by
  by_cases hs : z ⊆ v
  · rw [local_weight z d v hs]
    by_cases hz : z.Nodup
    · obtain ⟨u,he,huv⟩ := List.subperm_of_subset hz hs
      have hh := (localBilinears_positive cut U u hu V ((huv.map _).nodup hd)).2
      rw [← pairedReading_perm cut U z he,← he.length_eq]
      refine (mul_le_mul_of_nonneg_left hh (by rw [pow_mul]; positivity)).trans ?_
      rw [pow_mul,← mul_div_assoc, mul_div_right_comm,← div_pow]
      exact hc u huv
    · rw [pairedReading_eq,repeated_pair_zero colourPair (fun _ q => colourPair_commute q _)
        colourPair_square z hz,zero_mul,map_zero,zero_div,norm_zero,mul_zero]
      exact hb
  · have h : ∃ x ∈ z, x ∉ v := by
      by_contra! hh
      exact hs (fun {x} hx => hh x hx)
    obtain ⟨x,hx,hxv⟩ := h
    have he : (0:ℝ) ∈ z.map (fun p => if p ∈ v then d else 0) :=
      List.mem_map.mpr ⟨x,hx,if_neg hxv⟩
    rw [pairWeight,List.prod_eq_zero he,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact hb


theorem local_spin_bound (hu : Regular U) (V : GaugeField (N*2))
    (hd : (v.map fun p => p.1.1).Nodup) (d B : ℝ) (hb : 0 ≤ B)
    (hc : ∀ u, u.Sublist v → (d^2 / 2)^u.length * ‖amplitude cut U (localBilinears u V)‖ ≤ B)
    (z : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))
    (hz : z ⊆ v) (hw : w.map spinColour ⊆ v) :
    d^(2*z.length+w.length) * ‖pairedReading cut U z (word w)‖ ≤
      Real.sqrt w.length.factorial * B := by
  have h := pairedReading_abs cut U _ hu B hb
    (local_pair_bound cut U v hu V hd d B hb hc) z w
  have he : (w.map fun p => if spinColour p ∈ v then d else 0) = w.map (fun _ => d) :=
    List.map_congr_left fun p hp => if_pos (hw (List.mem_map.mpr ⟨p,hp,rfl⟩))
  rw [local_weight z d v hz,spinWeight,he,List.map_const',List.prod_replicate,← pow_add] at h
  exact h

end
end Paper.Occupied
