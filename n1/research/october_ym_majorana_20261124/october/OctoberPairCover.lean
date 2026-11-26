-- SPDX-License-Identifier: Apache-2.0
import YM.Corona.Fill

/-! Exact native connected-ball price of a pair on a periodic four-lattice. -/
set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.PairCover
open YM YM.Lattice YM.Lattice.Corona Finset Relation
open scoped Classical
variable {n : Side}

private lemma radial_path {D : Support n} {x y : Site n} (hx : x ∈ D)
    (h : ReflTransGen (Touch D 1) x y) :
    ∀ k ≤ separation x y, ∃ v ∈ D, separation x v = k := by
  induction h with
  | refl =>
    intro k hk
    have hk' : k = 0 := by simpa using hk
    exact ⟨x, hx, by simp [hk']⟩
  | @tail a b _ hab ih =>
    intro k hk
    by_cases ha : k ≤ separation x a
    · exact ih k ha
    · have hstep := hab.2.2
      have htri := separation_triangle x a b
      exact ⟨b, hab.2.1, by omega⟩

/-- Each center pays for at most 2B+1 different distances from x. The
connected union hits every integer distance from 0 to separation x y. -/
theorem diameter {X : Support n} (B : ℕ) {x y : Site n} (hx : x ∈ X) (hy : y ∈ X) :
    separation x y + 1 ≤ coverNumber B X * (2*B+1) := by
  classical
  obtain ⟨D, hD, hcard⟩ := coverNumber_realized B X
  let I (d : Site n) := Finset.Icc (separation x d - B) (separation x d + B)
  have hsub : range (separation x y + 1) ⊆ D.biUnion I := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := radial_path (hD.1 hx) (hD.2 x (hD.1 hx) y (hD.1 hy))
      k (by have := mem_range.mp hk; omega)
    obtain ⟨d, hd, hvd⟩ := halo_spec.mp hv
    apply mem_biUnion.mpr
    refine ⟨d, hd, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have h := separation_triangle x v d
      rw [separation_comm v d] at h
      omega
    · have h := separation_triangle x d v
      omega
  have hsize (d : Site n) : (I d).card ≤ 2*B+1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  calc
    separation x y + 1 = (range (separation x y + 1)).card := by simp
    _ ≤ (D.biUnion I).card := card_le_card hsub
    _ ≤ ∑ d ∈ D, (I d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ D, (2*B+1) := sum_le_sum fun i _ => hsize i
    _ = _ := by simp [hcard]

private theorem pair_cover_upper (x y : Site n) (B : ℕ) :
    coverNumber B ({x, y} : Support n) ≤ separation x y / (2*B+1) + 1 := by
  classical
  let k := 2*B+1
  have hk : 0 < k := by dsimp [k]; omega
  let t := separation x y / k
  let f (j : ℕ) := line x y (k*j + B)
  let D := (range (t+1)).image f
  have hmem (j : ℕ) (hj : j ≤ t) : f j ∈ D :=
    mem_image_of_mem _ (mem_range.mpr (by omega))
  have hc : Ships D (B+B+1) := by
    have hpath (j : ℕ) (hj : j ≤ t) : ReflTransGen (Touch D (B+B+1)) (f 0) (f j) := by
      apply line_path _ _ (fun i hi => hmem i (hi.trans hj))
      intro i _
      unfold f
      rw [Nat.mul_add, Nat.mul_one]
      apply (line_dist x y _ _ (by omega)).trans
      dsimp [k]
      omega
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact (Corona.sym (hpath i (by have := mem_range.mp hi; omega))).trans
      (hpath j (by have := mem_range.mp hj; omega))
  have hx : x ∈ halo B D := by
    refine halo_spec.mpr ⟨f 0, hmem 0 (Nat.zero_le _), ?_⟩
    rw [separation_comm]
    simpa [f] using (line_dist x y 0 B (Nat.zero_le _))
  have hy : y ∈ halo B D := by
    refine halo_spec.mpr ⟨f t, hmem t le_rfl, ?_⟩
    by_cases ht : separation x y ≤ k*t + B
    · simp [f, line_end x y ht]
    · have h := line_dist x y (k*t+B) (separation x y) (by omega)
      rw [line_end x y le_rfl] at h
      have hlt : separation x y < k * (t+1) := Nat.lt_mul_div_succ _ hk
      rw [Nat.mul_add, Nat.mul_one] at hlt
      change separation (line x y (k*t+B)) y ≤ B
      exact h.trans (by dsimp only [k] at hlt ⊢; omega)
  have hcover : covers B ({x,y} : Support n) D :=
    ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), ship_halo B hc⟩
  exact (list_cost B hcover).trans (card_image_le.trans (by simp [t,k]))

theorem pair_cover (x y : Site n) (B : ℕ) :
    coverNumber B ({x, y} : Support n) = separation x y / (2*B+1) + 1 := by
  refine le_antisymm (pair_cover_upper x y B) ?_
  have hd := diameter (X:=({x,y} : Support n)) B (x:=x) (y:=y) (by simp) (by simp)
  have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*B+1)).mpr
    (by omega : separation x y < coverNumber B ({x,y} : Support n) * (2*B+1))
  omega

end OctoberRecovery.PairCover

#print axioms OctoberRecovery.PairCover.diameter
#print axioms OctoberRecovery.PairCover.pair_cover
