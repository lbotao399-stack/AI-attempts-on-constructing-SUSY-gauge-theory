import DerivativeFields.PeriodLimits
import DerivativeFields.Linear

/-! # Two failures of weaker tests -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}

section
open LatticeGap.Xi LatticeDag.Xi Matrix Module
variable {I : Type} {Z : I → ℕ → ℕ → Fin k → ℂ} {v : I → ℕ → Fin k → ℂ}
variable {c : Fin k → ℂ}

/-! Why the rows must be allowed to use different periods. -/

def alternating : Unit → ℕ → ℕ → Fin 2 → ℂ :=
  fun _ i _ => ![1, ((i % 2 : ℕ) : ℂ)]

theorem alternating_box :
    Boxed alternating (fun p i => alternating p i 0) := by
  refine ⟨fun p => Eventually.of_forall fun i => tendsto_const_nhds, ?_⟩
  intro p
  refine ⟨{![1,0], ![1,1]}, Set.Finite.isCompact (by simp), Eventually.of_forall fun i => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [alternating,e]

theorem synchronized (l : ℕ → ℕ) (i N : ℕ) :
    (sampleMatrix alternating (fun _ => ()) (fun _ => l) i N).det = 0 := by
  simp [det_fin_two, sampleMatrix, alternating]

theorem not_thin : ¬ Thin alternating := by
  intro h
  let l : Fin 2 → ℕ → ℕ := fun j i => 2 * i + j.val
  have hl (j : Fin 2) : StrictMono (l j) := by
    intro i N h
    unfold l
    omega
  have e (i N : ℕ) : (sampleMatrix alternating (fun _ => ()) l i N).det = 1 := by
    have h₀ : 2 * i % 2 = 0 := by omega
    have h₁ : (2 * i + 1) % 2 = 1 := by omega
    simp [det_fin_two, sampleMatrix, alternating, l, h₀, h₁]
  obtain ⟨i,hi⟩ := (h (fun _ => ()) l hl 1 zero_lt_one).exists
  obtain ⟨N,hN⟩ := hi.exists
  simp only [e, norm_one] at hN
  exact (lt_irrefl _ hN)

theorem no_constant_relation :
    ¬ ∃ c : Fin 2 → ℂ, c ≠ 0 ∧
      ∀ p, IterLim (fun i N => alternating p i N ⬝ᵥ c) 0 :=
  fun h => not_thin ((thin_iff alternating_box).mpr h)

end

section
open Module
variable {X I : Type} [AddCommGroup X] [Module ℂ X]
open LatticeDag.Xi
variable {q : I → Dual ℂ X} {b : I → ℂ}
variable {R₀ : I → X → ℕ → ℕ → ℂ} {T : I → ℕ → ℕ → ℂ}
variable {m r : ℕ}

/-! Pointwise exact fitting without tight coefficients can give a false positive. -/

def collapsing (_ : Unit) (x : ℂ) (_ N : ℕ) : ℂ :=
  x * ((1 / ((N : ℝ) + 1) : ℝ) : ℂ)

theorem freely_exact (i N : ℕ) : ∃ c : ℂ, c * collapsing () 1 i N = 1 := by
  have e : collapsing () 1 i N ≠ 0 := by
    simp only [collapsing, one_mul, ne_eq, Complex.ofReal_eq_zero]
    exact (by positivity : (1 / ((N : ℝ) + 1) : ℝ) ≠ 0)
  exact ⟨_, inv_mul_cancel₀ e⟩

theorem collapsing_zero (p : Unit) (x : ℂ) :
    Tiny fun i N => collapsing p x i N - (0 : Module.Dual ℂ ℂ) x := by
  apply tiny_of_inner (g := fun _ => 0) _ tendsto_const_nhds
  apply Eventually.of_forall
  intro i
  have t := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [LinearMap.zero_apply, sub_zero, collapsing, comp_def, Complex.ofReal_zero,
    mul_zero] using t.const_mul x

theorem no_bounded_fit : ¬ FiniteFit collapsing (fun _ _ _ => 1) := by
  rw [finite_fit_iff (q := fun _ => 0) (b := fun _ => 1) collapsing_zero
    (fun _ => by simp only [sub_self]; exact LatticeDag.Split.Tiny.zero)]
  rintro ⟨x,hx⟩
  exact zero_ne_one (hx ())

end

#print axioms DerivativeFields.alternating
#print axioms DerivativeFields.alternating_box
#print axioms DerivativeFields.synchronized
#print axioms DerivativeFields.not_thin
#print axioms DerivativeFields.no_constant_relation
#print axioms DerivativeFields.collapsing
#print axioms DerivativeFields.freely_exact
#print axioms DerivativeFields.collapsing_zero
#print axioms DerivativeFields.no_bounded_fit

end DerivativeFields
end
