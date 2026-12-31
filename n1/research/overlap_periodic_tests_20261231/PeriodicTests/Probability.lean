import PeriodicTests.Cone
import PeriodicTests.Scalar

/-! Normalize nonzero positive tests on E4. The support only gets smaller and zero slots are free. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open MeasureTheory

def ProbabilityTest (f : Test) : Prop := PositiveTest f ∧ (∫ x, f x) = 1

theorem normalize {f : Test} (hf : HasCompactSupport f) (p : PositiveTest f) (hn : f ≠ 0) :
    ∃ (a : ℝ) (g : Test), 0 < a ∧ ProbabilityTest g ∧ tsupport g ⊆ tsupport f ∧ f = (a : ℂ) • g := by
  let u := fun x => (f x).re
  have e (x) : (u x : ℂ) = f x := Complex.ext rfl (by simp [u, (p x).2])
  have c : HasCompactSupport u := hf.comp_left (g := Complex.re) Complex.zero_re
  obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
    exact not_forall.mp fun h => hn (SchwartzMap.ext fun x => by rw [← e x, h x]; rfl)
  let a := ∫ x, u x
  have ha : 0 < a := (Complex.continuous_re.comp f.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    c (fun x => (p x).1) hx
  have eq : ∫ x, f x = (a : ℂ) := by
    have io : ∫ x, (u x : ℂ) = (a : ℂ) := integral_ofReal
    simpa only [e] using io
  have ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨a, (a : ℂ)⁻¹ • f, ha, ⟨?_, ?_⟩, tsupport_smul_sub _ _, ?_⟩
  · intro x
    rw [SchwartzMap.smul_apply, smul_eq_mul, ← e x, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact ⟨mul_nonneg (inv_pos.mpr ha).le (p x).1, Complex.ofReal_im _⟩
  · simp only [SchwartzMap.smul_apply, smul_eq_mul, integral_const_mul, eq, inv_mul_cancel₀ ne]
  · rw [smul_smul, mul_inv_cancel₀ ne, one_smul]

theorem positive_readings {P : Programme} {X : Auxiliary P} {k : ℕ} (V : Fin k → Label)
    (h : ∀ f : Fin k → Test, (∀ j, ProbabilityTest (f j)) → SepP X.d (List.ofFn f) →
      Budget (fun i N => famP X i N k V f))
    (f : Fin k → Test) (p : ∀ j, PositiveTest (f j)) (s : SepP X.d (List.ofFn f)) :
    Budget (fun i N => famP X i N k V f) := by
  classical
  by_cases z : ∃ j, f j = 0
  · obtain ⟨j, hj⟩ := z
    simp only [(multiP X).zero _ _ V f j hj]
    exact budget_zero
  push_neg at z
  rw [sepP_ofFn] at s
  choose a g _ pg sg eg using fun j => normalize (s.1 j) (p j) (z j)
  have gsep := (sepP_ofFn (d := X.d) g).mpr
    ⟨fun j => (s.1 j).isCompact.of_isClosed_subset (isClosed_tsupport _) (sg j), fun j => (sg j).trans (s.2.1 j),
      fun i j ij => (Set.prod_mono (sg i) (sg j)).trans (s.2.2 i j ij)⟩
  have ef (i N) : famP X i N k V f = (∏ j, (a j : ℂ)) * famP X i N k V g := by
    rw [show f = fun j => (a j : ℂ) • g j from funext eg]
    exact ((multiP X).map i N V).map_smul_univ (fun j => (a j : ℂ)) g
  simp only [ef]
  exact budget_mul _ (h g pg gsep)

end PeriodicTests

#print axioms PeriodicTests.normalize
#print axioms PeriodicTests.positive_readings
