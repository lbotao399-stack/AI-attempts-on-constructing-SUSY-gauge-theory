import PeriodicTests.Cone
import PeriodicTests.Scalar

/-! A support-safe multilinear expansion into at most three positive profiles per slot. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

def phase : Fin 3 → ℂ := ![1, Complex.I, -(1 + Complex.I)]

theorem expand_test {f : Test} {K : Set E4} (hf : HasCompactSupport f) (hu : tsupport f ⊆ interior K) :
    ∃ g : Fin 3 → Test, (∀ a, PositiveTest (g a)) ∧ (∀ a, tsupport (g a) ⊆ K) ∧
      f = ∑ a, phase a • g a := by
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := three_tests isOpen_interior hf hu
  refine ⟨![a,b,c], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ha.1
    · exact hb.1
    · exact hc.1
  · intro j
    fin_cases j
    · exact ha.2.trans interior_subset
    · exact hb.2.trans interior_subset
    · exact hc.2.trans interior_subset
  · simpa [phase, Fin.sum_univ_three] using e

theorem positive_suffices {P : Programme} {X : Auxiliary P} {k : ℕ} (V : Fin k → Label)
    (h : ∀ f : Fin k → Test, (∀ j, PositiveTest (f j)) → SepP X.d (List.ofFn f) →
      Budget (fun i N => famP X i N k V f)) (f : Fin k → Test) (s : SepP X.d (List.ofFn f)) :
    Budget (fun i N => famP X i N k V f) := by
  classical
  rw [sepP_ofFn] at s
  obtain ⟨K, hin, hc, ha⟩ := exists_boxes (fun j => (s.1 j).isCompact) (isOpen_cube X.d) s.2.1
    (isOpen_apart X.d_pos) s.2.2
  choose g pg sg eg using fun j => expand_test (K := blob (K j)) (s.1 j) (hin j)
  let w (r : Fin k → Fin 3) (j) := g j (r j)
  have sep (r) : SepP X.d (List.ofFn (w r)) := (sepP_ofFn (w r)).mpr
    ⟨fun j => (blob_compact (K j)).of_isClosed_subset (isClosed_tsupport _) (sg j (r j)),
      fun j => (sg j (r j)).trans (hc j),
      fun j l e => (Set.prod_mono (sg j (r j)) (sg l (r l))).trans (ha j l e)⟩
  let a (r : Fin k → Fin 3) := ∏ j, phase (r j)
  have e (i N) : famP X i N k V f = ∑ r, a r * famP X i N k V (w r) := by
    let F := (multiP X).map i N V
    change F f = ∑ r, a r * F (w r)
    rw [show f = fun j => ∑ z, phase z • g j z from funext eg, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => F.map_smul_univ (fun j => phase (r j)) (w r)
  simp only [e]
  exact budget_sum (x := fun r i N => a r * famP X i N k V (w r))
    fun r => budget_mul _ (h (w r) (fun j => pg j (r j)) (sep r))

end PeriodicTests

#print axioms PeriodicTests.expand_test
#print axioms PeriodicTests.positive_suffices
