import LatticeMove.ReflectOp

/-!
# The reflected integral and the reflected local polynomials
-/

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap LatticeDag LatticeDag.Exchange
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory
noncomputable section
namespace LatticeMove

variable {n : ℕ} [NeZero n]

/-! ## The gauge weight -/

theorem plaq_other {μ ρ σ : Fin 4} (h : ρ ≠ μ) (h' : σ ≠ μ) (U : Config n) (x : Site n) :
    plaq (rcfg μ U) x ρ σ = plaq U (rsite μ x) ρ σ := by
  simp only [plaq, rcfg_other h, rcfg_other h', rsite_step h, rsite_step h']

theorem step_comm (x : Site n) (μ ν : Fin 4) : advance (advance x μ) ν = advance (advance x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [advance]

theorem retreat_step {μ ν : Fin 4} (x : Site n) : advance (retreat x μ) ν = retreat (advance x ν) μ := by
  rw [← retreat_advance (advance (retreat x μ) ν) μ, step_comm, advance_retreat]

/-- A plaquette with one side along the axis goes to a conjugate of the inverse of its mirror image. -/
theorem plaq_self {μ σ : Fin 4} (h : σ ≠ μ) (U : Config n) (x : Site n) :
    plaq (rcfg μ U) x μ σ = (U (retreat (rsite μ x) μ, μ))⁻¹ * (plaq U (retreat (rsite μ x) μ) μ σ)⁻¹ *
      (U (retreat (rsite μ x) μ, μ))⁻¹⁻¹ := by
  simp only [plaq, rcfg_self, rcfg_other h, rsite_step h, rsite_step_self, ← retreat_step, advance_retreat]
  group

/-- One plane of the gauge weight. -/
def planeWeight (β : ℝ) (U : Config n) (ρ σ : Fin 4) : ℝ := ∏ x : Site n, plaquetteWeight β (fundamental (plaq U x ρ σ))

def rsiteE (μ : Fin 4) : Site n ≃ Site n := ⟨rsite μ, rsite μ, rsite_rsite μ, rsite_rsite μ⟩
def backE (μ : Fin 4) : Site n ≃ Site n :=
  ⟨fun x => retreat x μ, fun x => advance x μ, fun x => advance_retreat x μ, fun x => retreat_advance x μ⟩

theorem plane_self {μ σ : Fin 4} (h : σ ≠ μ) (β : ℝ) (U : Config n) :
    planeWeight β (rcfg μ U) μ σ = planeWeight β U μ σ := by
  unfold planeWeight
  simp only [plaq_self h, weight_conj, weight_inv]
  exact Equiv.prod_comp ((rsiteE μ).trans (backE μ)) fun x => plaquetteWeight β (fundamental (plaq U x μ σ))

theorem plane_swap (β : ℝ) (U : Config n) (ρ σ : Fin 4) : planeWeight β U σ ρ = planeWeight β U ρ σ := by
  unfold planeWeight
  exact Finset.prod_congr rfl fun x _ => by rw [plaq_swap, weight_inv]

theorem plane_rcfg {ρ σ : Fin 4} (hne : ρ ≠ σ) (μ : Fin 4) (β : ℝ) (U : Config n) :
    planeWeight β (rcfg μ U) ρ σ = planeWeight β U ρ σ := by
  by_cases h : ρ = μ
  · subst h; exact plane_self hne.symm β U
  by_cases h' : σ = μ
  · subst h'; rw [plane_swap, plane_self h, plane_swap]
  · unfold planeWeight
    simp only [plaq_other h h']
    exact Equiv.prod_comp (rsiteE μ) fun x => plaquetteWeight β (fundamental (plaq U x ρ σ))

theorem density_eq (β : ℝ) (U : Config n) :
    gaugeDensity β U = ∏ ρ : Fin 4, ∏ σ : Fin 4, if ρ < σ then planeWeight β U ρ σ else 1 := by
  unfold gaugeDensity planeWeight
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun σ _ => ?_
  by_cases h : ρ < σ
  · simp only [if_pos h, plaquette_eq]
  · simp only [if_neg h, Finset.prod_const_one]

theorem density_rcfg (μ : Fin 4) (β : ℝ) (U : Config n) : gaugeDensity β (rcfg μ U) = gaugeDensity β U := by
  rw [density_eq, density_eq]
  refine Finset.prod_congr rfl fun ρ _ => Finset.prod_congr rfl fun σ _ => ?_
  by_cases h : ρ < σ
  · simp only [if_pos h, plane_rcfg h.ne]
  · simp only [if_neg h]

/-! ## The integral -/

/-- The permutation of the links. -/
def rlink (μ : Fin 4) : Link n ≃ Link n where
  toFun l := if l.2 = μ then (retreat (rsite μ l.1) μ, l.2) else (rsite μ l.1, l.2)
  invFun l := if l.2 = μ then (retreat (rsite μ l.1) μ, l.2) else (rsite μ l.1, l.2)
  left_inv l := by
    by_cases h : l.2 = μ
    · simp only [h, if_true, rsite_back_self, rsite_rsite, retreat_advance]; rw [← h]
    · simp [h, rsite_rsite]
  right_inv l := by
    by_cases h : l.2 = μ
    · simp only [h, if_true, rsite_back_self, rsite_rsite, retreat_advance]; rw [← h]
    · simp [h, rsite_rsite]

theorem integral_rcfg (μ : Fin 4) (F : Config n → ℂ) :
    ∫ U, F (rcfg μ U) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  rw [← integral_flip μ F, ← Move.integral_links (rlink μ) fun U => F fun l => if l.2 = μ then (U l)⁻¹ else U l]
  congr 1
  funext U
  congr 1
  funext l
  by_cases h : l.2 = μ
  · simp only [rcfg, rlink, Equiv.coe_fn_mk, h, if_true]
  · simp only [rcfg, rlink, Equiv.coe_fn_mk, h, if_false]

/-- The reflection of an observable. -/
def mirO (μ : Fin 4) (O : Config n → Obs n) : Config n → Obs n := fun U => mir (mirT μ) (O (rcfg μ U))

theorem raw_mir (μ : Fin 4) (β m : ℝ) (O : Config n → Obs n) :
    ∫ U, (gaugeDensity β U : ℂ) * berezin U m (mirO μ O U) ∂linkMeasure n =
      (orderedMatrix (mirT (n := n) μ)).det * star (∫ U, (gaugeDensity β U : ℂ) * berezin U m (O U) ∂linkMeasure n) := by
  rw [← integral_rcfg μ, Complex.star_def, ← integral_conj, ← integral_const_mul]
  congr 1
  funext U
  rw [mirO, rcfg_rcfg, berezin_mir (mirT μ) (majorana_rcfg μ U m), density_rcfg, map_mul, Complex.conj_ofReal]
  simp only [Complex.star_def]
  ring

theorem mirO_one (μ : Fin 4) : mirO μ (fun _ : Config n => (1 : Obs n)) = fun _ => 1 := funext fun _ => mir_one _

/-- **The normalized expectation of a reflected observable is the complex conjugate.** -/
theorem expect_mir (μ : Fin 4) (β m : ℝ) (O : Config n → Obs n) : expect β m (mirO μ O) = star (expect β m O) := by
  set J := (orderedMatrix (mirT (n := n) μ)).det
  have hd : denominator (n := n) β m = J * star (denominator (n := n) β m) := by
    have := raw_mir (n := n) μ β m fun _ => 1
    rw [mirO_one] at this
    simpa only [denominator, Move.vacuum_eq] using this
  unfold expect
  rw [raw_mir, star_div₀]
  by_cases h0 : denominator (n := n) β m = 0
  · simp [h0]
  · have hs : star (denominator (n := n) β m) ≠ 0 := star_ne_zero.2 h0
    have hJ : J ≠ 0 := fun q => h0 (by rw [hd, q, zero_mul])
    conv_lhs => rw [hd]
    exact mul_div_mul_left _ _ hJ

/-! ## Local polynomials -/

def rstep (μ : Fin 4) (s : Step) : Step := if s.1 = μ then (s.1, !s.2) else s

theorem fund_star (u : SU2) : fundamental u⁻¹ = star (fundamental u) := XuGap.ActualU1GaugeAdmissionU01.fund_inv u

theorem edge_rcfg (μ : Fin 4) (U : Config n) (x : Site n) (s : Step) :
    edge (rcfg μ U) x s = edge U (rsite μ x) (rstep μ s) := by
  obtain ⟨ν, b⟩ := s
  by_cases h : ν = μ
  · subst h
    cases b <;> simp [edge, rstep, rcfg_self, fund_star, rsite_back_self, retreat_advance]
  · cases b <;> simp [edge, rstep, h, rcfg_other h, rsite_back h]

theorem move_rstep (μ : Fin 4) (x : Site n) (s : Step) : rsite μ (move x s) = move (rsite μ x) (rstep μ s) := by
  obtain ⟨ν, b⟩ := s
  by_cases h : ν = μ
  · subst h; cases b <;> simp [move, rstep, rsite_back_self, rsite_step_self]
  · cases b <;> simp [move, rstep, h, rsite_step h, rsite_back h]

theorem holonomy_rcfg (μ : Fin 4) (U : Config n) (x : Site n) (ss : List Step) :
    holonomy (rcfg μ U) x ss = holonomy U (rsite μ x) (ss.map (rstep μ)) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih => rw [List.map_cons, holonomy, holonomy, ih, edge_rcfg, move_rstep]

end LatticeMove
