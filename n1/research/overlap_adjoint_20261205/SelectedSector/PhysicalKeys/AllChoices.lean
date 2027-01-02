import PhysicalKeys.ZeroTable

/-! Sum independently over the full physical label at each occurrence. A missing receiver has zero value throughout the chart. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

variable [Fintype Y] [LinearOrder Y] {s q h χ B : ℝ}

def reading (h : ℝ) (τ : assignment A C k key) (x : Ω) (y : Finset Y) :=
  (h:ℂ)^y.card * table A C k key τ x y / (h:ℂ)^n

theorem zero_read (h : ℝ) (x : Ω) (y : Finset Y)
    (τ : assignment A C k key) (bad : τ ∉ Set.range (expand A C k key)) :
    reading A C k key h τ x y = 0 := by
  rw [reading,table_zero A C k key τ bad,mul_zero,zero_div]

theorem restrict_read (h : ℝ) (x : Ω) (y : Finset Y) (t : ∀ i, localLabel A C k key i) :
    reading A C k key h (expand A C k key t) x y =
      scaled (restrictOpen A key) (restrictPair C key) k h t x y := by
  rw [reading,table_agrees]
  rfl

theorem all_choices (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (b : squareRows C.price q) (x : Ω) (y : Finset Y) :
    HasSum (fun τ => reading A C k key h τ x y) (wordRead (A.read x) (C.read x) key h y) := by
  refine ((expand_injective A C k key).hasSum_iff (zero_read A C k key h x y)).mp ?_
  simp only [Function.comp_def,restrict_read]
  exact scaled_sum _ _ _ ha hh hs (fun i => o (key i)) (restrict_cap C key p)
    (restrict_square C key b) x y

theorem measurable_read [MeasurableSpace Ω] (ha : 0 ≤ α)
    (o : pathMeasurable A) (p : pathMeasurable C) (h : ℝ)
    (τ : assignment A C k key) (y : Finset Y) : Measurable (fun x => reading A C k key h τ x y) := by
  by_cases e : τ ∈ Set.range (expand A C k key)
  · obtain ⟨t,rfl⟩ := e
    simp only [restrict_read]
    exact observed _ _ _ ha (fun i j => o (key i) j) (fun i j => p (key i) (key j)) t h y
  · simp only [fun x => zero_read A C k key h x y τ e]
    exact measurable_const

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.reading
#print axioms XuGap.PhysicalKeys.zero_read
#print axioms XuGap.PhysicalKeys.restrict_read
#print axioms XuGap.PhysicalKeys.all_choices
#print axioms XuGap.PhysicalKeys.measurable_read
