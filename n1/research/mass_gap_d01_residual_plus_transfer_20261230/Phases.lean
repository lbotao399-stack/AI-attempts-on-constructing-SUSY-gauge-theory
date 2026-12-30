import MassLift.Pasting

/-! Use one test per label to price every scalar change at once. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

abbrev Rates := Label → Test →ₗ[ℂ] ℂ

def unitPhase (z : ℂ) : ℂ := (‖z‖ : ℂ) / z

theorem unitPhase_mul (z : ℂ) : unitPhase z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h]
  · exact div_mul_cancel₀ _ h

theorem unitPhase_bound (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h, unitPhase]
  · simp [unitPhase, norm_div, div_self (norm_ne_zero_iff.mpr h)]

def fiber (E : Rates) (g : Mark → Test) (V : Label) (p : Mark) : Test := by
  classical
  exact if V = p.1 then unitPhase (E V (g p)) • g p else 0

theorem fiber_tight (E : Rates) (g : Mark → Test) (V : Label) (p : Mark) :
    tsupport (fiber E g V p) ⊆ tsupport (g p) := by
  unfold fiber
  apply closure_mono
  intro x hx h
  exact hx (by split <;> simp [h])

theorem fiber_unit (E : Rates) (g : Mark → Test) (V : Label) (p : Mark)
    {r : ℕ} (h : UnitTest r (g p)) : UnitTest r (fiber E g V p) := by
  intro j hj
  unfold fiber
  split
  · rw [map_smul_eq_mul]
    exact mul_le_one₀ (unitPhase_bound _) (apply_nonneg _ _) (h j hj)
  · simp

theorem fiber_price (E : Rates) (g : Mark → Test) {A : Finset Label}
    (w : Word) (hw : ∀ p ∈ w, p.1 ∈ A) :
    ∑ V ∈ A, E V (w.map (fiber E g V)).sum =
      ((w.map fun p => ‖E p.1 (g p)‖).sum : ℝ) := by
  classical
  induction w with
  | nil => simp
  | cons p w ih =>
    have cost : ∑ V ∈ A, E V (fiber E g V p) = (‖E p.1 (g p)‖ : ℂ) := by
      rw [Finset.sum_eq_single_of_mem p.1 (hw p (by simp))]
      · simp [fiber, unitPhase_mul]
      · intro V _ h
        simp [fiber,h]
    simp only [List.map_cons, List.sum_cons, map_add, Finset.sum_add_distrib]
    rw [cost, ih (fun q hq => hw q (by simp [hq]))]
    simp

def BlockRate (A : Finset Label) (r : ℕ) (C : ℝ) (tr : Trajectory) (i : ℕ)
    (δ : ℝ) (E : Rates) : Prop :=
  ∀ V ∈ A, ∀ f : Test, Inside tr i δ [(V,f)] → UnitTest r f → ‖E V f‖ ≤ C

theorem all_prices {A : Finset Label} {r i : ℕ} {C δ : ℝ} {E : Rates}
    (hr : BlockRate A r C tr i δ E) {w : Word} (hw : ∀ p ∈ w, p.1 ∈ A)
    (hin : Inside tr i δ w) (hδ : 0 < δ) (sep : w.Pairwise (Sep δ))
    (g : Mark → Test) (hg : ∀ p ∈ w, tsupport (g p) ⊆ tsupport p.2)
    (hu : ∀ p ∈ w, UnitTest r (g p)) :
    (w.map fun p => ‖E p.1 (g p)‖).sum ≤ A.card * C := by
  have h (V : Label) (hV : V ∈ A) : ‖E V (w.map (fiber E g V)).sum‖ ≤ C := by
    have tight : ∀ p ∈ w, tsupport (fiber E g V p) ⊆ tsupport p.2 :=
      fun p hp => (fiber_tight E g V p).trans (hg p hp)
    refine hr V hV _ ?_ (paste_unit hδ sep _ tight fun p hp => fiber_unit E g V p (hu p hp))
    intro q hq x hx
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨p,hp,hs⟩ := paste_support _ _ tight hx
    exact hin p hp x hs
  have b := (norm_sum_le A (fun V => E V (w.map (fiber E g V)).sum)).trans
    (Finset.sum_le_sum h)
  rw [fiber_price E g w hw, Complex.norm_real, Real.norm_eq_abs,
    Finset.sum_const, nsmul_eq_mul] at b
  exact (le_abs_self _).trans b

#print axioms MassLift.Rates
#print axioms MassLift.unitPhase
#print axioms MassLift.unitPhase_mul
#print axioms MassLift.unitPhase_bound
#print axioms MassLift.fiber
#print axioms MassLift.fiber_tight
#print axioms MassLift.fiber_unit
#print axioms MassLift.fiber_price
#print axioms MassLift.BlockRate
#print axioms MassLift.all_prices

end MassLift
end
