import PhysicalSector.Differences

/-! Moving the finite differences through integrals and ordered limits. -/

noncomputable section
open Filter MeasureTheory GoT LatticeGap
open scoped Topology
namespace PhysicalSector

variable {l : List (Fin 4 → E4)} {y : Fin 4 → E4}

theorem differences_mul (l : List (Fin 4 → E4)) (g : (Fin 4 → E4) → ℂ) (y : Fin 4 → E4) (z : ℂ) :
    differences l (fun t => g t * z) y = differences l g y * z := by
  induction l generalizing y with
  | nil => rfl
  | cons _ _ ih => simp only [differences, ih, sub_mul]

theorem differences_congr {g h : (Fin 4 → E4) → ℂ}
    (hl : ∀ a ∈ l, spatial a) (hy : spatial y) (e : ∀ t, spatial t → g t = h t) :
    differences l g y = differences l h y := by
  induction l generalizing y with
  | nil => exact e _ hy
  | cons a l ih =>
    have sub : ∀ b ∈ l, spatial b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    rw [differences, differences, ih sub hy, ih sub (spatial_add hy (hl a (List.mem_cons_self ..)))]

theorem differences_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : (Fin 4 → E4) → X → ℂ} (hl : ∀ a ∈ l, spatial a) (hy : spatial y)
    (h : ∀ t, spatial t → Integrable (f t) μ) :
    Integrable (fun x => differences l (fun t => f t x) y) μ ∧
    (∫ x, differences l (fun t => f t x) y ∂μ) =
      differences l (fun t => ∫ x, f t x ∂μ) y := by
  induction l generalizing y with
  | nil => exact ⟨h _ hy, rfl⟩
  | cons a l ih =>
    have sub : ∀ b ∈ l, spatial b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    obtain ⟨ix, ex⟩ := ih sub hy
    obtain ⟨iz, ez⟩ := ih sub (spatial_add hy (hl a (List.mem_cons_self ..)))
    refine ⟨ix.sub iz, ?_⟩
    simp only [differences, integral_sub ix iz, ex, ez]

theorem differences_limit {X : Type*} {p : Filter X} {f : X → (Fin 4 → E4) → ℂ}
    {g : (Fin 4 → E4) → ℂ} (hl : ∀ a ∈ l, spatial a) (hy : spatial y)
    (h : ∀ t, spatial t → Tendsto (fun i => f i t) p (𝓝 (g t))) :
    Tendsto (fun i => differences l (f i) y) p (𝓝 (differences l g y)) := by
  induction l generalizing y with
  | nil => exact h _ hy
  | cons a l ih =>
    have sub : ∀ b ∈ l, spatial b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    exact (ih sub hy).sub (ih sub (spatial_add hy (hl a (List.mem_cons_self ..))))

/-- No uniformity in the period in the inner convergence. -/
theorem differences_box {f : ℕ → ℕ → (Fin 4 → E4) → ℂ} {g : ℕ → (Fin 4 → E4) → ℂ}
    (hl : ∀ a ∈ l, spatial a) (hy : spatial y)
    (h : ∀ t, spatial t → ∀ᶠ i in atTop, Tendsto (fun N => f i N t) atTop (𝓝 (g i t))) :
    ∀ᶠ i in atTop, Tendsto (fun N => differences l (f i N) y) atTop (𝓝 (differences l (g i) y)) := by
  induction l generalizing y with
  | nil => exact h _ hy
  | cons a l ih =>
    have sub : ∀ b ∈ l, spatial b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    filter_upwards [ih sub hy, ih sub (spatial_add hy (hl a (List.mem_cons_self ..)))]
      with i hi hi' using hi.sub hi'

#print axioms PhysicalSector.differences_mul
#print axioms PhysicalSector.differences_congr
#print axioms PhysicalSector.differences_integral
#print axioms PhysicalSector.differences_limit
#print axioms PhysicalSector.differences_box
end PhysicalSector
