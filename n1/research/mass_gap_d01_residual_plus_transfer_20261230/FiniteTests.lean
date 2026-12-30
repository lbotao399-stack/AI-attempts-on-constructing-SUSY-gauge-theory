import MassLift.PairTest

/-! A fixed list of at most the rank many ordered tests for each selection. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
variable {s : Selection P.R} {E : FieldNodes.Euclid P}
open Module

theorem select_tests {J H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (L : J → H →ₗ[ℂ] ℂ) (sep : ∀ x, (∀ j, L j x = 0) → x = 0)
    (n : ℕ) (K : Submodule ℂ H) (hn : finrank ℂ K ≤ n) :
    ∃ I : Finset J, I.card ≤ n ∧ ∀ x ∈ K, (∀ j ∈ I, L j x = 0) → x = 0 := by
  classical
  induction n generalizing K with
  | zero =>
    have hK : K = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hn)
    refine ⟨∅,by simp, fun x hx _ => ?_⟩
    simpa only [hK,Submodule.mem_bot] using hx
  | succ n ih =>
    by_cases hk : K = ⊥
    · exact ⟨∅,by simp,fun x hx _ => by simpa only [hk,Submodule.mem_bot] using hx⟩
    obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have not_all : ¬ ∀ j, L j x = 0 := fun h => ne (sep x h)
    obtain ⟨j,hj⟩ := not_forall.1 not_all
    have lt : K ⊓ LinearMap.ker (L j) < K := by
      refine lt_of_le_of_ne inf_le_left fun e => ?_
      have h : x ∈ K ⊓ LinearMap.ker (L j) := by rwa [e]
      exact hj (LinearMap.mem_ker.1 h.2)
    have bd := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨I,hi,hs⟩ := ih (K ⊓ LinearMap.ker (L j)) (by omega)
    refine ⟨insert j I, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hi), ?_⟩
    intro y hy h
    exact hs y ⟨hy,LinearMap.mem_ker.2 (h j (Finset.mem_insert_self _ _))⟩
      fun a ha => h _ (Finset.mem_insert_of_mem ha)

def Detects (s : Selection P.R) (I : Finset Probe) : Prop :=
  ∀ V, (∀ j ∈ I, detector s j V = 0) → V = 0

theorem finite_tests (fr : FieldNodes.FreeLimit P E) (s : Selection P.R) :
    ∃ I : Finset Probe, I.card ≤ finrank ℂ Third ∧ Detects s I := by
  obtain ⟨I,hi,hs⟩ := select_tests (detector s) (separates fr s)
    (finrank ℂ Third) ⊤ (by rw [finrank_top])
  exact ⟨I,hi,fun V => hs V (Submodule.mem_top)⟩

def Sampled (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, ∃ I : Finset Probe, I.card ≤ finrank ℂ Third ∧ Detects s I ∧
    ∀ j ∈ I, Tiny fun i N => source0 X (s.p i) (s.c N) j - source X (s.p i) (s.c N) j

theorem PairTest.sample (t : PairTest X) (fr : FieldNodes.FreeLimit P E) : Sampled X := by
  intro s
  obtain ⟨I,hi,hs⟩ := finite_tests fr s
  exact ⟨I,hi,hs,fun j _ => t s j⟩

#print axioms MassLift.select_tests
#print axioms MassLift.Detects
#print axioms MassLift.finite_tests
#print axioms MassLift.Sampled
#print axioms MassLift.PairTest.sample

end MassLift
end
