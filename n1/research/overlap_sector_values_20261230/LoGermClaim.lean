import LoClaim

/-!
# Local holomorphic rotations before projection, with an explicit change of center
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner LorentzCorner
namespace LorentzGerm

/-- A real rapidity in the third spatial direction. -/
def boost (t : ℝ) : SL2 :=
  ⟨!![(Real.exp (t/2) : ℂ),0;0,(Real.exp (-(t/2)) : ℂ)], by
    rw [Matrix.det_fin_two]
    change (Real.exp (t/2) : ℂ) * (Real.exp (-(t/2)) : ℂ) - 0 * 0 = 1
    rw [zero_mul,sub_zero,← Complex.ofReal_mul, ← Real.exp_add,add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one]⟩

/-- The same positive spectral measures determine real and Euclidean time.
Only nonnegative Euclidean times are used. -/
def Heat (T : Theory) (K : ℝ → T.H →L[ℂ] T.H) : Prop :=
  ∀ v : T.H, ∃ μ : Measure E4, IsFiniteMeasure μ ∧ μ forwardConeᶜ = 0 ∧
    (∀ x : E4, ⟪v,T.U.trans x v⟫_ℂ =
      ∫ p, Complex.exp (Complex.I * ((x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ : ℝ) : ℂ)) ∂μ) ∧
    ∀ t : ℝ, 0 ≤ t → ⟪v,K t v⟫_ℂ = ∫ p, (Real.exp (-t * p 0) : ℂ) ∂μ

def Recenter (T : Theory) (K : ℝ → T.H →L[ℂ] T.H) (v w : T.H) : Prop :=
  ∃ x : E4, ∃ t u : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ K t v = T.U.trans x (K u w)

/-- Raw words may be moved in the Euclidean time direction before turning them.
An analytic vector is only required on a neighborhood of each angle. -/
def Patch (T : Theory) (K : ℝ → T.H →L[ℂ] T.H) (F : ℝ → T.H) : Prop :=
  (∀ a, F (a+2*Real.pi) = F a ∨ F (a+2*Real.pi) = -F a) ∧
  ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ W : ℂ → T.H, DifferentiableOn ℂ W (Metric.ball 0 δ) ∧
    ∀ t : ℝ, |t| < δ → Recenter T K (W t) (F (a+t)) ∧
      W (-(t:ℂ) * Complex.I) = T.U.lor (boost t) (F a)

/-- After projection there is no remaining displacement of the center. -/
def Disc (T : Theory) (c : ℝ → T.H) : Prop :=
  Function.Periodic (fun a => ‖c a‖) (2 * Real.pi) ∧
  ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ W : ℂ → T.H, DifferentiableOn ℂ W (Metric.ball 0 δ) ∧
    ∀ t : ℝ, |t| < δ → W t = c (a+t) ∧ W (-(t:ℂ) * Complex.I) = T.U.lor (boost t) (c a)

def HeatClaim : Prop :=
  ∀ {T : Theory}, T.U.SpectrumIn forwardCone →
    ∃ K, Heat T K ∧ ∀ L, Heat T L → ∀ t : ℝ, 0 ≤ t → K t = L t

def ShiftClaim : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H}, Heat T K →
    ∀ E, Projection T E → ∀ v w, Recenter T K v w → E v = E w

def DiscClaim : Prop :=
  ∀ {T : Theory} {c : ℝ → T.H}, Disc T c → (∀ a, c a = c 0) ∧
    (c (2*Real.pi) = -c 0 → c 0 = 0) ∧ ∀ A : SL2, T.U.lor A (c 0) = c 0

def WordClaim : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H}, Heat T K →
    ∀ E, Projection T E → ∀ F, Patch T K F →
      (∀ a, E (F a) = E (F 0)) ∧ (F (2*Real.pi) = -F 0 → E (F 0) = 0) ∧
      ∀ A : SL2, T.U.lor A (E (F 0)) = (E (F 0) : T.H)

def Family (T : Theory) (K : ℝ → T.H →L[ℂ] T.H) {ι : Type}
    (v : ι → T.H) (F : ι → ℝ → T.H) : Prop :=
  Dense ((Submodule.span ℂ (Set.range v)) : Set T.H) ∧
    ∀ i, Recenter T K (v i) (F i 0) ∧ Patch T K (F i)

def GroupClaim : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {ι : Type} {v : ι → T.H} {F : ι → ℝ → T.H},
    Heat T K → Family T K v F → Invariant T ∧ (Seed T → Covariant T → Central T)

#print axioms LorentzGerm.boost
#print axioms LorentzGerm.Heat
#print axioms LorentzGerm.Recenter
#print axioms LorentzGerm.Patch
#print axioms LorentzGerm.Disc
#print axioms LorentzGerm.HeatClaim
#print axioms LorentzGerm.ShiftClaim
#print axioms LorentzGerm.DiscClaim
#print axioms LorentzGerm.WordClaim
#print axioms LorentzGerm.Family
#print axioms LorentzGerm.GroupClaim
end LorentzGerm
