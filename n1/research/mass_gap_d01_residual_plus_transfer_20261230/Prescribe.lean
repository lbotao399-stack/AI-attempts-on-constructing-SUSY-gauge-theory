import MassLift.TwoMaps
import MassLift.Target
import LatticeDag.Prescriptions

/-! Apply the gluing to the prescribed varying masses and a separate zero-mass system. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
variable {tr : Trajectory} {Z : Submodule ℂ Fam}
open BoundsSplit Filter

variable {a : ℕ → ℕ → ℝ} {R : ℕ → Renormalization tr} {𝓕 : Submodule ℂ Fam}

theorem coherent (p : Prescriptions tr a R 𝓕) (reflected : ReflectedIntegral tr) :
    Coherence R (OneMap.null tr 𝓕) :=
  ⟨null_refl reflected p.frefl_mem,null_par p.fpar_mem,p.refl,p.par,p.older⟩

theorem keeps_prescription (p : Prescriptions tr a R 𝓕) {A : Renormalization tr}
    (ha : Glued R (OneMap.null tr 𝓕) A) : OneMap.One tr a R 𝓕 A := by
  refine ⟨ha.cov,?_,ha.all,?_⟩
  · have h₁ : OneMap.null tr 𝓕 ≤ 𝓕 := fun F hF => hF.1
    have h₂ : (⨆ n, LinearMap.range (fam (R n))) ≤ 𝓕 :=
      iSup_le fun n => by
        rintro _ ⟨W,rfl⟩
        exact p.mem n W
    exact fun V => sup_le h₂ h₁ (ha.mem V)
  · obtain ⟨c,hc,V,hV,e,d⟩ := p.plus
    exact ⟨c,hc,V,hV,e,by simpa using add_mem (ha.base V hV) d⟩

/-- All coefficients of the weight-six input agree if positive mass
corrections lower the dimension. The test derivatives vanish separately. -/
theorem shared_of_filtered {t : Trajectory} {A : Renormalization tr} {B : Renormalization t}
    (h : ∀ i N (V : Third), A.ren i N V.val [] - B.ren i N V.val [] ∈ polyDim 5) :
    Shared A B := by
  intro V hV
  funext i N
  change A.ren i N V = B.ren i N V
  rw [one_term A hV,one_term B hV,sub_eq_zero.1 (low_zero le_rfl (h i N ⟨V,hV⟩))]

theorem prescribed_pair {S : ℕ → Renormalization (massless tr)} {W : Submodule ℂ Fam}
    (p : Prescriptions tr a R 𝓕) (reflected : ReflectedIntegral tr)
    (s : Coherence S W)
    (h : ∀ i N (V : Third), (R 6).ren i N V.val [] - (S 6).ren i N V.val [] ∈ polyDim 5) :
    ∃ (A : Renormalization tr) (B : Renormalization (massless tr)),
      OneMap.One tr a R 𝓕 A ∧ Glued S W B ∧ Shared A B := by
  obtain ⟨A,B,ha,hb,e⟩ := shared_maps (coherent p reflected) s (shared_of_filtered h)
  exact ⟨A,B,keeps_prescription p ha,hb,e⟩

theorem shared_top {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    (h : Shared P.R (atZero X)) : SameTop X := by
  apply same_of_lower
  refine Eventually.of_forall fun i => Eventually.of_forall fun N V => ?_
  have e : P.R.ren i N V.val = X.R0.ren i N V.val :=
    congrFun (congrFun (h V.val V.property) i) N
  rw [e,sub_self]
  exact zero_mem _

#print axioms MassLift.coherent
#print axioms MassLift.keeps_prescription
#print axioms MassLift.shared_of_filtered
#print axioms MassLift.prescribed_pair
#print axioms MassLift.shared_top

end MassLift
end
