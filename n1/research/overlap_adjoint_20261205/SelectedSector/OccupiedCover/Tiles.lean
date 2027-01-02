import OccupiedCover.Projection

/-! Tile an arbitrarily large fixed halo by a bounded number of native balls. Integer quotient and remainder also cover negative displacements and all wraps. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

def tiles (a b : ℕ) (x : Site n) : Finset (Site n) :=
  Finset.univ.image (fun v : Fin 4 → Fin (2*a+1) =>
    torusShift x (fun i => (b:ℤ)*actualBoxOffset a v i))

omit [NeZero n] in
theorem tiles_card (a b : ℕ) (x : Site n) : (tiles a b x).card ≤ (2*a+1)^4 := by
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_pi]

theorem tile (hb : 0 < b) (h : nativeSupDist x y ≤ a*b) :
    y ∈ region b (tiles a b x) := by
  obtain ⟨r,e,hr⟩ := nativeSupSpec x y
  letI : NeZero b := ⟨hb.ne'⟩
  let q : Index := fun i => r i / (b:ℤ)
  have bound (i) : |q i| ≤ (a:ℤ) := by
    simpa [q] using quotient_distance (L := b) (b := a) 0 (r i) ((hr i).trans (Int.ofNat_le.mpr h))
  let v : Fin 4 → Fin (2*a+1) := fun i =>
    ⟨(q i + (a:ℤ)).toNat,by have g := abs_le.mp (bound i); omega⟩
  have eq : actualBoxOffset a v = q := by
    ext i
    change ((q i + (a:ℤ)).toNat:ℤ)-a = q i
    have g := abs_le.mp (bound i)
    omega
  let p : Index := fun i => (b:ℤ)*q i
  have mem : torusShift x p ∈ tiles a b x :=
    Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by rw [eq]⟩
  refine mem_region.mpr ⟨_,mem,distance_le (r := r-p) ?_ ?_⟩
  · rw [← split_shift, add_sub_cancel,e]
  · intro i
    have t := Int.emod_add_mul_ediv (r i) (b:ℤ)
    have u := Int.emod_nonneg (r i) (show (b:ℤ) ≠ 0 by omega)
    have w := Int.emod_lt_of_pos (r i) (show (0:ℤ) < b by omega)
    simp only [Pi.sub_apply,p,q,abs_le]
    omega

theorem tile_region {s : Finset (Site n)} (hb : 0 < b) (a : ℕ) :
    region (a*b) s ⊆ region b (s.biUnion (tiles a b)) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_region.mp hx
  obtain ⟨z,hz,d⟩ := mem_region.mp (tile hb e)
  exact mem_region.mpr ⟨z,Finset.mem_biUnion.mpr ⟨_,hy,hz⟩,d⟩

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.tiles
#print axioms XuGap.OccupiedCover.tiles_card
#print axioms XuGap.OccupiedCover.tile
#print axioms XuGap.OccupiedCover.tile_region
