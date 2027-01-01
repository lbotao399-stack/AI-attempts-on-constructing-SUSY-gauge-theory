import ThermalWords.ScaledFields

/-! The donor Berezin functional, including arbitrary contacts and degree mixtures, times one top coefficient. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
variable [NeZero n] {r : ℂ}
open LatticeGap LatticeDag.Ordered LatticeDag.Exchange
open XuGap.OriginalMeasure
variable {S : Op n} {K : A}

omit [NeZero n] in
theorem polynomial_mon (x : Slot n → A) (l : List (Slot n)) :
    polynomial x (mon l) = productRows x l.get := by
  have e : (List.ofFn fun j => x (l.get j)) = l.map x := by
    have he := List.map_ofFn (n := l.length) (f := l.get) x
    simpa only [List.ofFn_get,Function.comp_def] using he.symm
  simp [polynomial,mon,map_list_prod,List.map_map,Function.comp_def,
    FreeAlgebra.lift_ι_apply,productRows,e]

theorem all_polynomials (h : Filled F occupation) (hr : r ≠ 0) (e : Equation F S r K)
    (s : Skew (orderedMatrix (charge * S))) (P : Obs n) :
    F.vacuum (polynomial (mixed F r) P * K) =
      berezinOf (charge * S) P * F.vacuum (top (mixed F r) * K) := by
  induction (mem_mon P) using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,rfl⟩ := hp
    rw [polynomial_mon,berezinOf_mon]
    exact all_ranks F h hr e s _
  | zero => simp
  | add p q _ _ ih jh => simp only [map_add,add_mul,ih,jh]
  | smul a p _ ih => simp only [map_smul,smul_mul_assoc,ih]

theorem centered_polynomials (h : Filled F occupation) (hr : r ≠ 0) (e : Equation F S r K)
    (s : Skew (orderedMatrix (charge * S))) (P : Obs n) :
    F.vacuum (polynomial (r • col F false) P * K) =
      berezinOf (charge * S) (order P) * F.vacuum (top (mixed F r) * K) := by
  rw [← contacts F h hr,all_polynomials F h hr e s]

#print axioms ThermalWords.polynomial_mon
#print axioms ThermalWords.all_polynomials
#print axioms ThermalWords.centered_polynomials

end ThermalWords
end
