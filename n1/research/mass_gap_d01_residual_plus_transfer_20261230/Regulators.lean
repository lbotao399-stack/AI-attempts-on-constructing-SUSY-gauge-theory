import MassLift.JointMap
import MassLift.TailMean
import MassLift.Prescribe
import MassLift.Either

/-! Two ways of choosing the maps before testing the analytic bounds. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {Z : Submodule ℂ Fam} {u : ℕ → ℕ → ℝ}
open Filter
variable {a : ℕ → ℕ → ℝ} {R : ℕ → Renormalization tr} {𝓕 : Submodule ℂ Fam}
variable {S : ℕ → Renormalization (massless tr)} {W : Submodule ℂ Fam}

theorem agree_of_lower {t : Trajectory} {A : Renormalization tr} {B : Renormalization t}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
      A.ren i N V.val [] - (u i N : ℂ) • B.ren i N V.val [] ∈ polyDim 5) :
    Agreement u (fam A) (fam B) := by
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hn
  intro V hV γ
  change A.ren i N V γ = (u i N : ℂ) • B.ren i N V γ
  by_cases e : γ = []
  · subst γ
    exact sub_eq_zero.1 (low_zero le_rfl (hn ⟨V,hV⟩))
  · rw [no_derivatives A hV i N γ e,no_derivatives B hV i N γ e,smul_zero]

theorem Agreement.top {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    (h : Agreement u (fam P.R) (fam (atZero X))) : ScaledTop X u := by
  apply scaled_of_lower
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hn
  intro V
  have e : P.R.ren i N V.val [] = (u i N : ℂ) • X.R0.ren i N V.val [] :=
    hn V.val V.property []
  rw [e,sub_self]
  exact zero_mem _

theorem Coupled.agree {t : Trajectory} {A : Renormalization tr} {B : Renormalization t}
    (h : Coupled u A B) : Agreement u (fam A) (fam B) := by
  refine Eventually.of_forall fun i => Eventually.of_forall fun N V hV γ => ?_
  rw [h V hV]

theorem coupled_pair (p : Prescriptions tr a R 𝓕) (reflected : ReflectedIntegral tr)
    (s : Coherence S W) (b : BoundedUnit u)
    (h : Related (OneMap.null tr 𝓕) u (R 6) (S 6)) :
    ∃ (A : Renormalization tr) (B : Renormalization (massless tr)),
      OneMap.One tr a R 𝓕 A ∧ Glued S W B ∧ Coupled u A B := by
  obtain ⟨A,B,ha,hb,e⟩ := coupled_maps (coherent p reflected) s b h
  exact ⟨A,B,keeps_prescription p ha,hb,e⟩

theorem late_pair (p : Prescriptions tr a R 𝓕) (reflected : ReflectedIntegral tr)
    (s : Coherence S W)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
      (R 6).ren i N V.val [] - ((1 - tr.m i N)⁻¹ : ℝ) •
        (S 6).ren i N V.val [] ∈ polyDim 5) :
    ∃ (A : Renormalization tr) (B : Renormalization (massless tr)),
      OneMap.One tr a R 𝓕 A ∧ Glued S W B ∧ Agreement (twoSlots tr) (fam A) (fam B) := by
  have d : Agreement (twoSlots tr) (fam (R 6)) (fam (S 6)) := by
    apply agree_of_lower
    filter_upwards [h] with i hi
    filter_upwards [hi,twoSlots_eventually tr i] with N hn k
    intro V
    rw [k,Complex.coe_smul]
    exact hn V
  obtain ⟨A,B,ha,hb,e⟩ := tail_maps (coherent p reflected) s d
  exact ⟨A,B,keeps_prescription p ha,hb,e⟩

theorem twoSlots_bounded (tr : Trajectory) : BoundedUnit (twoSlots tr) :=
  ⟨2,twoSlots_bound tr⟩

#print axioms MassLift.agree_of_lower
#print axioms MassLift.Agreement.top
#print axioms MassLift.Coupled.agree
#print axioms MassLift.coupled_pair
#print axioms MassLift.late_pair
#print axioms MassLift.twoSlots_bounded

end MassLift
end
