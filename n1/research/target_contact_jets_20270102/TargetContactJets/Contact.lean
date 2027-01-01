import TargetContactJets.Coincidence
import TargetContactJets.Project

/-! Realize each finite cut by a normal differential operator along the total diagonal. Test derivatives are used, with the factor i to the inverse order. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
def sample (u : Data d) (i : ι) (h : ℤ) (f : Local (d i) → ℂ) (x : Chart 4) :=
  ∑ k ∈ Finset.range (h+1).toNat, ∑ a : Fin k → Fin (4*d i),
    (u ⟨i,k,a⟩ / Complex.I^k) *
      (iteratedFDeriv ℝ k f (together (d i) x)) (fun j => unitAxis (liftIndex (a j)))

theorem symbol (u : Data d) (i : ι) (h : ℤ) (p : Chart (4*d i)) (x : Chart 4) :
    sample u i h (fun y => Complex.exp (phaseMap p y)) x = cut u i h p := by
  unfold sample cut through block
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [at_contact,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ Complex.I_ne_zero),mul_comm]

theorem sample_congr (u : Data d) (i : ι) (h : ℤ) {f g : Local (d i) → ℂ} {x : Chart 4}
    (e : f =ᶠ[𝓝 (together (d i) x)] g) : sample u i h f x = sample u i h g x := by
  unfold sample
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(e.iteratedFDeriv ℝ k).self_of_nhds]

theorem local_zero (u : Data d) (i : ι) (h : ℤ) {f : Local (d i) → ℂ} {x : Chart 4}
    (e : together (d i) x ∉ tsupport f) : sample u i h f x = 0 := by
  have t : f =ᶠ[𝓝 (together (d i) x)] (fun _ => 0) :=
    notMem_tsupport_iff_eventuallyEq.mp e
  rw [sample_congr u i h t,sample]
  simp

end
end TargetContactJets

#print axioms TargetContactJets.sample
#print axioms TargetContactJets.symbol
#print axioms TargetContactJets.sample_congr
#print axioms TargetContactJets.local_zero
