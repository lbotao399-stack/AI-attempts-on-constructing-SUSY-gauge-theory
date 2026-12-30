import Std

/-! Four-bit vectors in F₂⁴ and six-bit period labels.
Vector bit 0 is direction 1. Period bits 0,...,5 are 12,13,14,23,24,34.
A finite set of labels is encoded by the bits of a natural number.
-/
namespace PeriodMask

def bit (u i : Nat) := (u >>> i) % 2

def minor (u v i j : Nat) : Nat :=
  (bit u i * bit v j + bit u j * bit v i) % 2

def wedge (u v : Nat) : Nat :=
  minor u v 0 1 + 2 * minor u v 0 2 + 4 * minor u v 0 3 +
  8 * minor u v 1 2 + 16 * minor u v 1 3 + 32 * minor u v 2 3

def pf (b : Nat) : Nat :=
  (bit b 0 * bit b 5 + bit b 1 * bit b 4 + bit b 2 * bit b 3) % 2

/-- Over F₂ two nonzero vectors are dependent precisely if equal. -/
def independent (u v : Nat) : Bool := u != 0 && v != 0 && u != v

/-- AP is the nonzero character 1111, so only three combinations matter. -/
def containsAP (u v : Nat) : Bool := u == 15 || v == 15 || (u ^^^ v) == 15

def image (hit : Bool) : List Nat :=
  (List.range 16).flatMap fun u =>
    ((List.range 16).filter fun v => independent u v && containsAP u v == hit).map (wedge u)

def pack : List Nat → Nat
  | [] => 0
  | b :: bs => 2^b ||| pack bs

def labels (mask : Nat) : List Nat := (List.range 64).filter mask.testBit
def sector (h : Nat) : List Nat := (List.range 64).filter fun b => pf b == h

theorem mem_pack (b : Nat) (bs : List Nat) : (pack bs).testBit b = true ↔ b ∈ bs := by
  induction bs with
  | nil => simp [pack]
  | cons a bs ih =>
    simp only [pack, Nat.testBit_or, Nat.testBit_two_pow, ih, Bool.or_eq_true,
      List.mem_cons, decide_eq_true_eq]
    rw [eq_comm (a := a) (b := b)]

theorem mem_image (b : Nat) (hit : Bool) : (pack (image hit)).testBit b = true ↔
    ∃ u < 16, ∃ v < 16, independent u v = true ∧ containsAP u v = hit ∧ wedge u v = b := by
  simp only [mem_pack, image, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, beq_iff_eq]
  simp only [and_assoc]


def Generated (hit : Bool) (b : Nat) : Prop :=
  ∃ u < 16, ∃ v < 16, independent u v = true ∧ containsAP u v = hit ∧ wedge u v = b

-- Evaluate 16 × 16 pairs once per branch. Named constants keep the rest of
-- the proof independent of the cost of the kernel reductions.
def gapMask : Nat := 7602499850217918334
def hitMask : Nat := 6794982966952064
def evenMask : Nat := 7609294833184870399
def oddMask : Nat := 10837449240524681216

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem gap_image : pack (image false) = gapMask := by decide
theorem hit_image : pack (image true) = hitMask := by decide
theorem even_image : pack (sector 0) = evenMask := by decide
theorem odd_image : pack (sector 1) = oddMask := by decide

theorem gap_iff (b : Nat) : gapMask.testBit b = true ↔ Generated false b := by
  rw [← gap_image]; exact mem_image b false

theorem hit_iff (b : Nat) : hitMask.testBit b = true ↔ Generated true b := by
  rw [← hit_image]; exact mem_image b true

theorem even_iff (b : Nat) : evenMask.testBit b = true ↔ b < 64 ∧ pf b = 0 := by
  rw [← even_image, mem_pack]
  simp only [sector, List.mem_filter, List.mem_range, beq_iff_eq]

theorem odd_iff (b : Nat) : oddMask.testBit b = true ↔ b < 64 ∧ pf b = 1 := by
  rw [← odd_image, mem_pack]
  simp only [sector, List.mem_filter, List.mem_range, beq_iff_eq]

theorem zero_excluded : ¬ Generated false 0 ∧ ¬ Generated true 0 := by
  rw [← gap_iff, ← hit_iff]; decide

theorem disjoint (b : Nat) : ¬ (Generated false b ∧ Generated true b) := by
  rw [← gap_iff, ← hit_iff, ← Bool.and_eq_true, ← Nat.testBit_and,
    show gapMask &&& hitMask = 0 by decide, Nat.zero_testBit]
  decide

theorem even_partition (b : Nat) :
    b < 64 ∧ pf b = 0 ↔ b = 0 ∨ Generated false b ∨ Generated true b := by
  rw [← gap_iff, ← hit_iff, ← even_iff,
    show evenMask = (2^0 ||| (gapMask ||| hitMask)) by decide,
    Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  rw [eq_comm (a := 0) (b := b)]

theorem rank_two (b : Nat) :
    b < 64 ∧ pf b = 0 ∧ b ≠ 0 ↔ Generated false b ∨ Generated true b := by
  constructor
  · rintro ⟨h, hp, hn⟩
    exact ((even_partition b).mp ⟨h, hp⟩).resolve_left hn
  · intro hg
    have he := (even_partition b).mpr (Or.inr hg)
    refine ⟨he.1, he.2, ?_⟩
    intro hb
    subst b
    exact hg.elim zero_excluded.1 zero_excluded.2

theorem all_classes (b : Nat) :
    b < 64 ↔ b = 0 ∨ Generated false b ∨ Generated true b ∨ oddMask.testBit b = true := by
  rw [odd_iff]
  have he := even_partition b
  have hpf : pf b < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    by_cases hz : pf b = 0
    · rcases he.mp ⟨h,hz⟩ with rfl | h₁ | h₂
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h₁)
      · exact Or.inr (Or.inr (Or.inl h₂))
    · exact Or.inr (Or.inr (Or.inr ⟨h,by omega⟩))
  · rintro (h | h | h | h)
    · exact (he.mpr (Or.inl h)).1
    · exact (he.mpr (Or.inr (Or.inl h))).1
    · exact (he.mpr (Or.inr (Or.inr h))).1
    · exact h.1

theorem distinct_labels (m : Nat) : (labels m).Nodup :=
  List.Nodup.sublist List.filter_sublist (show (List.range 64).Nodup by decide)

theorem counts :
    (labels gapMask).length = 28 ∧ (labels hitMask).length = 7 ∧
    (labels evenMask).length = 36 ∧ (labels oddMask).length = 28 := by decide

theorem hit_list : labels hitMask = [7,25,30,42,45,51,52] := by decide

theorem gap_list : labels gapMask =
    [1,2,3,4,5,6,8,9,10,11,16,17,20,21,24,31,32,34,36,38,40,47,48,55,56,59,61,62] :=
  by decide

theorem mem_gap (b : Nat) : b ∈ labels gapMask ↔ Generated false b := by
  rw [labels, List.mem_filter, List.mem_range, gap_iff]
  exact ⟨And.right, fun h => ⟨((rank_two b).mpr (Or.inl h)).1, h⟩⟩

theorem mem_hit (b : Nat) : b ∈ labels hitMask ↔ Generated true b := by
  rw [labels, List.mem_filter, List.mem_range, hit_iff]
  exact ⟨And.right, fun h => ⟨((rank_two b).mpr (Or.inr h)).1, h⟩⟩

theorem labels_sector (h : Nat) : labels (pack (sector h)) = sector h := by
  apply List.filter_congr
  intro b hb
  rw [Bool.eq_iff_iff, mem_pack, sector, List.mem_filter]
  exact ⟨And.right, fun e => ⟨hb,e⟩⟩

theorem parity_counts : (sector 0).length = 36 ∧ (sector 1).length = 28 := by
  rw [← labels_sector 0, ← labels_sector 1, even_image, odd_image]
  exact counts.2.2

end PeriodMask
