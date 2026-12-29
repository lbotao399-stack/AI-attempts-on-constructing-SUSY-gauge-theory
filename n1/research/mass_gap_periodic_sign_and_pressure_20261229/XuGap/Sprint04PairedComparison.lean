import XuGap.Sprint04RelativeFloor
import XuGap.Sprint04WickResponse

/-!
Specialization to four complete minus lines in the surplus-eight sector.
The basis is the physical site basis, with the two chiralities indexed by
the corresponding summands. The estimates do not count sparse sites in
the surrounding torus.
-/
noncomputable section
open scoped InnerProduct
open Set
namespace XuGap.Sprint04

abbrev Line (n : ℕ) := (Fin 4 → Fin n) × Fin 3

variable {n : ℕ}

def partners (s : Finset (Line n)) : Finset (Half n) :=
  (s ×ˢ (Finset.univ : Finset (Fin 2))).map
    ⟨fun p => (p.1.1, p.2, p.1.2), by
      rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩ h
      simp at h
      simp [h]⟩

theorem partners_count (s : Finset (Line n)) (hs : s.card = 4) :
    (partners s).card = 8 := by
  simp [partners, Finset.card_product, hs]

theorem partners_mem (s : Finset (Line n)) (u : Fin 4 → Fin n) (i : Fin 2) (j : Fin 3) :
    (u, i, j) ∈ partners s ↔ (u, j) ∈ s := by
  simp [partners, Finset.mem_map]

def columnCost (c t B : ℝ) := c * t + B * (1 + c * t)

def rowCost (c : ℝ) := Real.sqrt 12 * c

def defectCost (c t B d : ℝ) :=
  (1 + columnCost c t B) * d * rowCost c + columnCost c t B * 8 * (1 + rowCost c)

variable {E α κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
  (b : OrthonormalBasis (Slot n) ℂ E) (s : Finset (Line n))

def plus : Op E := mask b (plusSlots n)

def capped : Op E := plus b + mask b (detector (partners s))

/-- All deterministic parameters refer to the same background pair.
Uniformity in period requires the same numerical inputs throughout.
The orbit condition only compares row norms, so signed seams are allowed. -/
structure Matched (W C V D : Op E) (c t B d : ℝ) : Prop where
  side : 0 < n
  four : s.card = 4
  neutral : Transition W (plus b) C
  charged : Transition V (capped b s) D
  neutralOrth : W† = W
  chargedOrth : V† = V
  freeColumns : Columns b C c
  orbit : ∀ i, ∃ S : Finset (Slot n), S.card = n ^ 4 ∧
    ∀ j ∈ S, ‖(C†) (b j)‖ = ‖(C†) (b i)‖
  cost : 0 ≤ c ∧ 0 ≤ t ∧ 0 ≤ B
  floor : ∀ u, ‖W (plus b u)‖ ≤ t * ‖V (plus b u)‖
  detect : ∀ z, V z = z → plus b z = 0 → ‖z‖ ≤ B * ‖capped b s z‖
  occupied : LocalDefect b (V - W) d

variable {W C V D : Op E} {c t B d : ℝ}

theorem paired_comparison (H : Matched b s W C V D c t B d) :
    Module.finrank ℂ (LinearMap.range W.toLinearMap) = 6 * n ^ 4 ∧
    Module.finrank ℂ (LinearMap.range V.toLinearMap) = 6 * n ^ 4 + 8 ∧
    D - C = (1 - C) * (V - W) * D ∧
    Columns b D (columnCost c t B) ∧
    TraceBound (D - C) (defectCost c t B d) ∧
    Columns b (D†) (rowCost c + defectCost c t B d) ∧
    ∀ U : Op E, U† = U → (∀ i, ∃ a : ℂ, U (b i) = a • b i) →
      hs b (U * D) ≤ (rowCost c + defectCost c t B d) * hs b U := by
  have h8 := partners_count s H.four
  obtain ⟨r₀,r₁⟩ := occupied_ranks b _ h8 H.neutral H.charged
  have nest : plus b * capped b s = plus b := cap_nested b _
  have hp : (plus b)† = plus b := mask_self b _
  have hg : (capped b s)† = capped b s := by rw [capped, map_add, hp, mask_self]
  obtain ⟨hc, ht, hB⟩ := H.cost
  have hD : Columns b D (columnCost c t B) :=
    columns_from_floor b H.neutral H.charged hp H.chargedOrth H.neutralOrth hg nest
      hc ht hB H.freeColumns H.floor H.detect
  have hC : Columns b (C†) (rowCost c) :=
    rows_of_orbits b (pow_pos H.side 4) (slot_card n) hc H.freeColumns H.orbit
  have hc' : 0 ≤ rowCost c := by unfold rowCost; positivity
  have hd' : 0 ≤ columnCost c t B := by unfold columnCost; positivity
  have htr : TraceBound (D - C) (defectCost c t B d) :=
    eight_slot_trace b _ h8 H.neutral H.charged hd' hc' hD hC H.occupied
  exact ⟨r₀, r₁, H.neutral.nested H.charged nest, hD, htr,
    charged_rows b hC htr, fun _ => charged_local_hs b hc' hC htr⟩

theorem paired_pressure [DecidableEq κ] (H : Matched b s W C V D c t B d)
    (T : WickTable (Slot n) α κ) {j g : ℝ} (h0 : wick b T C D 0 ≠ 0)
    (hresp : ∀ x ∈ Icc (0 : ℝ) 1, wick b T C D x ≠ 0 →
      ‖insertion b T C D x‖ ≤ j * ‖wick b T C D x‖ ∧
      ‖twoLeg b T C D x‖ ≤ g * ‖wick b T C D x‖) :
    (∀ x ∈ Icc (0 : ℝ) 1, wick b T C D x ≠ 0) ∧
    |Real.log ‖wick b T C D 1‖ - Real.log ‖wick b T C D 0‖| ≤
      j + defectCost c t B d * g := by
  obtain ⟨_, _, _, _, htr, _, _⟩ := paired_comparison b s H
  exact wick_pressure b T C D htr h0 hresp

end XuGap.Sprint04

#print axioms XuGap.Sprint04.partners_count
#print axioms XuGap.Sprint04.partners_mem
#print axioms XuGap.Sprint04.paired_comparison
#print axioms XuGap.Sprint04.paired_pressure
