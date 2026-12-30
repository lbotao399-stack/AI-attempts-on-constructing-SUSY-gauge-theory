import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace OriginalActualReadWindowPathCover948

variable {Site : Type*} [DecidableEq Site]

omit [DecidableEq Site] in
/-- A literal sequence of physical nearest-neighbor path sites, extended
past its read length harmlessly. The triangle inequality is supplied by
the actual native signed sup-distance in the source application. -/
theorem pathDistance_add (d : Site → Site → ℕ) (w : ℕ → Site) (n : ℕ)
    (hself : ∀ v, d v v=0)
    (htri : ∀ u v z, d u z ≤ d u v+d v z)
    (hstep : ∀ i, i<n → d (w i) (w (i+1))≤1) :
    ∀ i k, i+k≤n → d (w i) (w (i+k))≤k := by
  intro i k
  induction k with
  | zero => intro hi; simpa using Nat.le_of_eq (hself (w i))
  | succ k ih =>
    intro hi
    have hk : i+k≤n := by omega
    have hl : i+k<n := by omega
    have r := htri (w i) (w (i+k)) (w (i+k+1))
    have s := add_le_add (ih hk) (hstep (i+k) hl)
    exact r.trans s

/-- Sample an actual path at intervals r. Repeated physical sites are
not counted twice by the center set, and only decrease its cardinality. -/
def sampledCenters (w : ℕ → Site) (n r : ℕ) : Finset Site :=
  (Finset.range (n/r+1)).image (fun k=>w (k*r))

theorem sampledCenters_card (w : ℕ → Site) (n r : ℕ) :
    (sampledCenters w n r).card ≤ n/r+1 := by
  unfold sampledCenters
  simpa using (Finset.card_image_le (s:=Finset.range (n/r+1)) (f:=fun k=>w (k*r)))

/-- Every actual determining window of radius R around EVERY physical
path read lies in the sampled b-balls once R+r≤b. No window-cardinality
factor occurs in the cover, and the whole read support is retained. -/
theorem sampledCenters_cover_read (d : Site → Site → ℕ) (w : ℕ → Site)
    (n r R b : ℕ) (hr : 0<r) (hfit : r+R≤b)
    (hself : ∀ v, d v v=0)
    (htri : ∀ u v z, d u z≤d u v+d v z)
    (hstep : ∀ i, i<n→ d (w i) (w (i+1))≤1)
    (i : ℕ) (hi : i≤n) (x : Site) (hx : d (w i) x≤R) :
    ∃ c ∈ sampledCenters w n r, d c x≤b := by
  let k:=i/r
  have hk : k≤n/r := Nat.div_le_div_right hi
  have hkrem : k*r+i%r=i := by
    dsimp [k]
    simpa [Nat.mul_comm] using Nat.div_add_mod i r
  have hrem : i%r<r := Nat.mod_lt _ hr
  have hki : k*r+i%r≤n := by omega
  have hd := pathDistance_add d w n hself htri hstep (k*r) (i%r) hki
  rw [hkrem] at hd
  refine ⟨w (k*r), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · exact (htri (w (k*r)) (w i) x).trans (by omega)

omit [DecidableEq Site] in
/-- Consecutive retained sampled centers are themselves within r in the
actual path metric, so the sampled list yields a connected ball cover. -/
theorem sampledCenters_consecutive (d : Site → Site → ℕ) (w : ℕ → Site)
    (n r : ℕ)
    (hself : ∀ v, d v v=0)
    (htri : ∀ u v z, d u z≤d u v+d v z)
    (hstep : ∀ i, i<n→ d (w i) (w (i+1))≤1)
    (k : ℕ) (hk : k+1≤n/r) :
    d (w (k*r)) (w ((k+1)*r))≤r := by
  have hkn : (k+1)*r≤n :=
    (Nat.mul_le_mul_right r hk).trans (Nat.div_mul_le_self n r)
  rw [Nat.add_mul, one_mul] at hkn ⊢
  exact pathDistance_add d w n hself htri hstep (k*r) r hkn

/-- With a delayed ball b at least four, sampling every floor(b/2) gives
at most 3(1+n/b) centers and contains a fixed query radius R≤b/4. -/
theorem sampledCenters_half_radius_card (w : ℕ → Site) (n b : ℕ) (hb : 4≤b) :
    (sampledCenters w n (b/2)).card ≤ 3*(n/b+1) := by
  have hp : 0<b := by omega
  have hr : 0<b/2 := by omega
  have hbr : b≤3*(b/2) := by omega
  have hlt : n < (n/b+1)*b := (Nat.div_lt_iff_lt_mul hp).1 (by omega)
  have hmul := Nat.mul_le_mul_left (n/b+1) hbr
  have ht : n < (3*(n/b+1))*(b/2) := by
    calc
      n < (n/b+1)*b := hlt
      _ ≤ (n/b+1)*(3*(b/2)) := hmul
      _ = (3*(n/b+1))*(b/2) := by ring
  have hd : n/(b/2)<3*(n/b+1) := (Nat.div_lt_iff_lt_mul hr).2 ht
  exact (sampledCenters_card w n (b/2)).trans (by omega)

theorem sampledCenters_half_radius_cover (d : Site → Site → ℕ) (w : ℕ → Site)
    (n R b : ℕ) (hb : 4≤b) (hR : R≤b/4)
    (hself : ∀ v, d v v=0)
    (htri : ∀ u v z, d u z≤d u v+d v z)
    (hstep : ∀ i, i<n→ d (w i) (w (i+1))≤1)
    (i : ℕ) (hi : i≤n) (x : Site) (hx : d (w i) x≤R) :
    ∃ c ∈ sampledCenters w n (b/2), d c x≤b :=
  sampledCenters_cover_read d w n (b/2) R b (by omega) (by omega)
    hself htri hstep i hi x hx

end OriginalActualReadWindowPathCover948

#print axioms OriginalActualReadWindowPathCover948.pathDistance_add
#print axioms OriginalActualReadWindowPathCover948.sampledCenters_card
#print axioms OriginalActualReadWindowPathCover948.sampledCenters_cover_read
#print axioms OriginalActualReadWindowPathCover948.sampledCenters_consecutive

#print axioms OriginalActualReadWindowPathCover948.sampledCenters_half_radius_card
#print axioms OriginalActualReadWindowPathCover948.sampledCenters_half_radius_cover
