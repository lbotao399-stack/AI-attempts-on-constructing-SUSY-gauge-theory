import PriceOrbit

/-! # Face factors attached to the connected components of the flags -/

noncomputable section
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical

variable {G : Gauge} {n : Side}

def priceAttach (r : ℝ → ℝ) (D : Support n) (U : Config G n) : ℝ :=
  ∏ p : WilsonStartup.Cell n,
    if Disjoint (touched p) D then 1 else r (G.chord (faceValue U p) ^ 2)

theorem priceAttach_gauge (r : ℝ → ℝ) (D : Support n) (U : Config G n)
    (k : Site n → G.El) : priceAttach r D (gauge k U) = priceAttach r D U := by
  simp only [priceAttach, face_gauge, G.chord_conj]

theorem priceAttach_continuous {r : ℝ → ℝ} (hr : Continuous r) (D : Support n) :
    Continuous (priceAttach (G := G) r D) := by
  unfold priceAttach
  refine continuous_finsetProd _ fun p _ => ?_
  by_cases h : Disjoint (touched p) D
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    exact hr.comp ((G.continuous_chord.comp (continuous_travel ..)).pow 2)

theorem priceAttach_measurable {r : ℝ → ℝ} (hr : Continuous r) (D : Support n) :
    Measurable (priceAttach (G := G) r D) :=
  (priceAttach_continuous (G := G) hr D).measurable

theorem priceAttach_oriented (r : ℝ → ℝ) (D : Support n) (s : Signed) (x : Site n)
    (U : Config G n) :
    priceAttach r (D.image (affine s x)) U = priceAttach r D (pull s x U) := by
  let e : Equiv.Perm (WilsonStartup.Cell n) := Equiv.ofBijective (Face.send s x)
    ⟨Face.injective_send s x, Finite.injective_iff_surjective.mp (Face.injective_send s x)⟩
  unfold priceAttach
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun p _ => ?_
  have ht : touched (e p) = (touched p).image (affine s x) := Work.H03.touched_send s x p
  have hc : G.chord (faceValue (pull s x U) p) = G.chord (faceValue U (e p)) :=
    Face.send_price U p s x G.chord G.chord_inv (fun k g => G.chord_conj g k)
  simp only [ht, Finset.disjoint_image (aff_inj s x), hc]

/-- A face meeting a component lies entirely inside its padded region. -/
theorem priceAttach_touched {a : BudgetPoint} (ha : 2 ≤ a.B) {D : Support n}
    {p : WilsonStartup.Cell n} (h : ¬ Disjoint (touched p) D) :
    touched p ⊆ region a D := by
  obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.mp h
  intro y hy
  refine Finset.mem_biUnion.mpr ⟨x, hxD, (mem_pad a y x).mpr ?_⟩
  have h1 := visit_near p hx
  have h2 := visit_near p hy
  have h3 := separation_triangle x p.1 y
  rw [separation_comm y p.1] at h2
  omega

theorem priceAttach_local (r : ℝ → ℝ) {a : BudgetPoint} (ha : 2 ≤ a.B)
    (D : Support n) : LocalOn (region a D) (priceAttach (G := G) r D) := by
  intro U V hUV
  unfold priceAttach
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h : Disjoint (touched p) D
  · simp only [if_pos h]
  · have he : faceValue U p = faceValue V p :=
      face_local p U V (agrees_mono hUV (fun _ hz => priceAttach_touched ha h hz))
    rw [he]

theorem priceAttach_final (r : ℝ → ℝ) {a : BudgetPoint} (ha : 2 ≤ a.B)
    (D : Support n) : UsesFinal a.threshold (region a D) (priceAttach (G := G) r D) :=
  fun U V hUV _ => priceAttach_local r ha D U V hUV

/-- Each face meeting the flags contributes once, including when its factor is zero. -/
theorem priceAttach_parts (r : ℝ → ℝ) {a : BudgetPoint} (ha : 2 ≤ a.B)
    (D : Support n) (U : Config G n) :
    (∏ q ∈ parts a D, priceAttach r q U) = priceAttach r D U := by
  unfold priceAttach
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h : Disjoint (touched p) D
  · rw [if_pos h]
    exact Finset.prod_eq_one fun q hq =>
      if_pos (Finset.disjoint_of_subset_right (Ac.lives (pad a) D hq).1 h)
  obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.mp h
  have hcover : (parts a D).biUnion id = D := Ac.reconstruct (pad a) D
  rw [← hcover] at hxD
  obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hxD
  have hqhit : ¬ Disjoint (touched p) q := Finset.not_disjoint_iff.mpr ⟨x, hx, hxq⟩
  have hmiss (z : Support n) (hz : z ∈ parts a D) (hne : z ≠ q) :
      Disjoint (touched p) z := by
    refine Finset.disjoint_left.mpr fun y hy hyz => ?_
    exact Finset.disjoint_left.mp (Ac.separate (pad a) D hz hq hne)
      (subset_region a z hyz) (priceAttach_touched ha hqhit hy)
  rw [Finset.prod_eq_single_of_mem q hq _, if_neg hqhit, if_neg h]
  intro z hz hne
  exact if_pos (hmiss z hz hne)

end Paper.Occupied
