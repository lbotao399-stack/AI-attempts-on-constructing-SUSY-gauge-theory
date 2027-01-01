import TargetContactJets.Order
import TargetContactJets.Linearity
import TargetContactJets.Band
import TargetContactJets.Select

/-! The lost band on arbitrary compact smooth tests, before choosing any probe. The charged order is allowed to start below zero. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
def omitted (u : Data d) (i : ι) (h : ℤ) (j : ℕ) (f : Local (d i) → ℂ) (x : Chart 4) :=
  ∑ k ∈ Finset.Ico (h+1).toNat (h+2*(j:ℤ)+1).toNat, ∑ a : Fin k → Fin (4*d i),
    -(u ⟨i,k,a⟩ / Complex.I^k *
      (iteratedFDeriv ℝ k f (together (d i) x)) (fun l => unitAxis (liftIndex (a l))))

theorem omission (u : Data d) (i : ι) (h : ℤ) (j : ℕ) (f : Local (d i) → ℂ) :
    omitted u i h j f =
      fun x => -(sample u i (h+2*(j:ℤ)) f x - sample u i h f x) := by
  ext x
  simp only [omitted,sample,Finset.sum_neg_distrib]
  rw [Finset.sum_Ico_eq_sub _ (show (h+1).toNat ≤ (h+2*(j:ℤ)+1).toNat by omega)]

theorem signed_omission (u : Data d) (i : ι) (h : ℤ) (j : ℕ) {f : Local (d i) → ℂ}
    (a : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
    -(diagonal u i (h+2*(j:ℤ)) f - diagonal u i h f) =
      ∫ x, omitted u i h j f x := by
  rw [omission,integral_neg,integral_sub (admissible u i _ a c) (admissible u i _ a c)]
  rfl

theorem singleton_zero (u : Data d) (z : NoSingleton u)
    (i : ι) (e : d i = 0) (h : ℤ) (f : Local (d i) → ℂ) :
    diagonal u i h f = 0 := by
  have v : ∀ (k : ℕ) (a : Fin k → Fin (4*d i)), u ⟨i,k,a⟩ = 0 :=
    fun k a => z ⟨i,k,a⟩ e
  simp only [diagonal,sample,v,zero_div,zero_mul,Finset.sum_const_zero,integral_zero]

end
end TargetContactJets

#print axioms TargetContactJets.omitted
#print axioms TargetContactJets.omission
#print axioms TargetContactJets.signed_omission
#print axioms TargetContactJets.singleton_zero
