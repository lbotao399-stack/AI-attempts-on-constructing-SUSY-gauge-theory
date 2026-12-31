import TargetReconstruction.FluxInputs.Nodes

namespace TargetReconstruction.Flux.MeanOdd
open Paper Finset
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {ρ : ℝ}

abbrev Site (n : ℕ) := Fin 3 → Fin n

def center (a : Site n) := inSpace fun i => (a i : ℝ)

def Far (ρ : ℝ) (a b : Site n) := ∃ i, 4 * ρ < |(a i : ℝ) - (b i : ℝ)|

def Apart (f g : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0

/-- A spatial component larger in magnitude than the time component implies spacelike separation. -/
theorem negative (u : Fin 4 → ℝ) (i : Fin 3) (h : |u 3| < |u i.castSucc|) :
    lorentzForm u u < 0 := by
  have b := single_le_sum (f := fun j : Fin 3 => u j.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  have e : lorentzForm u u = -(∑ j : Fin 3, u j.castSucc ^ 2) + u 3 ^ 2 := by
    simp [lorentzForm, Fin.sum_univ_four, Fin.sum_univ_three, Paper.metric, pow_two]
    ring
  rw [e]
  linarith [sq_lt_sq.mpr h]

/-- All coordinates of a translated support stay within the given radius of its center. -/
theorem coord {f : Test} (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ) {a x : Space}
    (hx : x ∈ tsupport (f.compSubConstCLM ℂ a)) (i : Fin 4) :
    -ρ ≤ x i - a i ∧ x i - a i ≤ ρ := by
  have h : x - a ∈ tsupport f :=
    map_mem_closure (f := fun z : Space => z - a) (by fun_prop) hx fun _ hz => hz
  exact abs_le.mp ((PiLp.norm_apply_le (x - a) i).trans (hf _ h))

/-- Distant sites have spacelike separated translated supports. -/
theorem separated {a b : Site n} (hab : Far ρ a b) {f g : Test}
    (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ) (hg : ∀ x ∈ tsupport g, ‖x‖ ≤ ρ) :
    Apart (f.compSubConstCLM ℂ (center a)) (g.compSubConstCLM ℂ (center b)) := by
  obtain ⟨i, hi⟩ := hab
  intro x hx y hy
  have tx := coord hf hx 3
  have ty := coord hg hy 3
  have sx := coord hf hx i.castSucc
  have sy := coord hg hy i.castSucc
  have t (c : Site n) : center c 3 = 0 := Fin.snoc_last (α := fun _ : Fin 4 => ℝ) 0 (fun j => (c j : ℝ))
  have s (c : Site n) : center c i.castSucc = (c i : ℝ) := Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) 0 (fun j => (c j : ℝ)) i
  rw [t] at tx ty
  rw [s] at sx sy
  apply negative _ i
  change |x 3 - y 3| < |x i.castSucc - y i.castSucc|
  refine lt_of_le_of_lt (b := 2 * ρ) (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
  rcases lt_abs.mp hi with h | h
  · exact lt_abs.mpr (.inl (by linarith))
  · exact lt_abs.mpr (.inr (by linarith))

/-- The number of sites close to a fixed site is bounded independently of the lattice size. -/
theorem count (hρ : 1 ≤ ρ) (a : Site n) [DecidablePred fun b => ¬ Far ρ a b] :
    ((univ.filter fun b => ¬ Far ρ a b).card : ℝ) ≤ (9 * ρ) ^ 3 := by
  let m := ⌊4 * ρ⌋
  let box := Fintype.piFinset fun _ : Fin 3 => Icc (-m) m
  have hm : 0 ≤ m := Int.le_floor.mpr (by push_cast; linarith)
  have hcard : (univ.filter fun b => ¬ Far ρ a b).card ≤ box.card := by
    apply card_le_card_of_injOn (fun b i => (a i : ℤ) - (b i : ℤ))
    · intro b hb
      apply Fintype.mem_piFinset.mpr
      intro i
      have h : |(a i : ℝ) - (b i : ℝ)| ≤ 4 * ρ :=
        le_of_not_gt fun h => (mem_filter.mp hb).2 ⟨i,h⟩
      have h' : |(a i : ℤ) - (b i : ℤ)| ≤ m := Int.le_floor.mpr (by push_cast; exact h)
      exact mem_Icc.mpr (abs_le.mp h')
    · intro b _ c _ h
      funext i
      have e : (b i : ℤ) = (c i : ℤ) := sub_right_injective (congrFun h i)
      exact Fin.ext (by exact_mod_cast e)
  refine (Nat.cast_le.mpr hcard).trans ?_
  simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [show (m : ℝ) ≤ 4 * ρ from Int.floor_le _]

end
end TargetReconstruction.Flux.MeanOdd
