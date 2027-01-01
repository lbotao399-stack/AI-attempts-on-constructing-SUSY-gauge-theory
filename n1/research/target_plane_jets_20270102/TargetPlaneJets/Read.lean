import TargetPlaneJets.Coordinates
import TargetPlaneJets.Entries

/-! Reduced transform and absolute summability of the full ordered coordinate jets. The sign convention is exp(+i p·x). -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
variable (χ : Test (4*(n+1))) (hc : HasCompactSupport ⇑χ)
  {a : Local n} {δ : ℝ} {T : Index n → Test (4*(n+1)) →L[ℂ] ℂ}
  (s : Fits a δ χ) (q : Prices a δ T)
def testAt (l : List (Fin (4*n))) (z : Index n) (p : Chart (4*n)) :=
  wave χ hc (shift_smooth offset_smooth (vector z)) l p

def displacement (X : Momentum n) (i : Fin (4*n)) :=
  X (finProdFinEquiv.symm i).2.succ (finProdFinEquiv.symm i).1 - X 0 (finProdFinEquiv.symm i).1

theorem insertion (u : GoT.E4) (z : Index n) (x : Local n) (i : Fin (4*n)) :
    letter (shift offset (vector z)) i x =
    Complex.I * (displacement (place u z x) i:ℂ) := by
  obtain ⟨⟨μ,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [letter,difference u,displacement,Equiv.symm_apply_apply]

theorem actual_test (u : GoT.E4) (z : Index n) (x : Local n)
    (l : List (Fin (4*n))) {P : Momentum n} (h : Conserving P) :
    testAt χ hc l z (forgetOrigin P) x =
      χ x * ((l.map fun i => Complex.I * (displacement (place u z x) i:ℂ)).prod *
        Complex.exp (linearPhase P (place u z x))) := by
  simp only [testAt,wave,dress_apply,amplitude,factor,insertion u,exact_phase u,insert_forget h]

def reduced (T : Index n → Test (4*(n+1)) →L[ℂ] ℂ) :=
   series χ hc offset_smooth T []

include s q in
theorem reduced_smooth : ContDiff ℝ ∞ (reduced χ hc T) :=
  continuous_jets χ hc offset_smooth s q []

include s q in
theorem reduced_entry {k : ℕ} (v : Fin k → Fin (4*n)) (p : Chart (4*n)) :
    HasSum (fun z => T z (testAt χ hc (List.ofFn v) z p))
      (iteratedFDeriv ℝ k (reduced χ hc T) p fun i => unitAxis (v i)) := by
  rw [reduced,entries χ hc offset_smooth s q,List.append_nil]
  exact (finite_price χ hc offset_smooth s q _ p).hasSum

end
end TargetPlaneJets

#print axioms TargetPlaneJets.testAt
#print axioms TargetPlaneJets.displacement
#print axioms TargetPlaneJets.insertion
#print axioms TargetPlaneJets.actual_test
#print axioms TargetPlaneJets.reduced
#print axioms TargetPlaneJets.reduced_smooth
#print axioms TargetPlaneJets.reduced_entry
