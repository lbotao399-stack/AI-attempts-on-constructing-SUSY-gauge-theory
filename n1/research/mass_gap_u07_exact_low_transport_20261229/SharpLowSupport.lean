import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Propagation on a common position space

Several internal degrees of freedom can have the same position.
The space can in particular be a finite periodic graph with all
retained positions placed in the microscopic torus.
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [PseudoMetricSpace X]

def Propagates (s : I → X) (t : J → X) (r : ℝ)
    (A : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J) : Prop :=
  ∀ j v, (∀ i, dist (t j) (s i) ≤ r → v i = 0) → A v j = 0

variable {s : I → X} {t : J → X} {u : K → X} {r d : ℝ}
    {A B : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J}
    {C : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ K}

theorem Propagates.mono (h : Propagates s t r A) (e : r ≤ d) : Propagates s t d A :=
  fun j v hv => h j v fun i hi => hv i (hi.trans e)

theorem propagation_zero (s : I → X) (t : J → X) (r : ℝ) :
    Propagates s t r (0 : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J) :=
  fun _ _ _ => rfl

theorem propagation_id (s : I → X) : Propagates s s 0 (LinearMap.id (R := ℂ)) :=
  fun j _ h => h j (dist_self _).le

theorem Propagates.add (h : Propagates s t r A) (k : Propagates s t r B) :
    Propagates s t r (A+B) := by
  intro j v hv
  rw [add_apply,PiLp.add_apply,h j v hv,k j v hv,zero_add]

theorem Propagates.sub (h : Propagates s t r A) (k : Propagates s t r B) :
    Propagates s t r (A-B) := by
  intro j v hv
  rw [sub_apply,PiLp.sub_apply,h j v hv,k j v hv,sub_zero]

theorem Propagates.scale (h : Propagates s t r A) (a : ℂ) :
    Propagates s t r (a • A) := by
  intro j v hv
  rw [LinearMap.smul_apply,PiLp.smul_apply,h j v hv,smul_zero]

theorem Propagates.comp (k : Propagates t u d C) (h : Propagates s t r A) :
    Propagates s u (d+r) (C.comp A) := by
  intro l v hv
  apply k
  intro j hj
  exact h j v fun i hi => hv i ((dist_triangle _ (t j) _).trans (add_le_add hj hi))

theorem Propagates.adj (h : Propagates s t r A) :
    Propagates t s r (adjoint A) := by
  classical
  intro i v hv
  have he : ⟪EuclideanSpace.single i (1:ℂ), adjoint A v⟫_ℂ = 0 := by
    rw [adjoint_inner_right,PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hk : dist (s i) (t j) ≤ r
    · rw [hv j hk,inner_zero_right]
    · have hw : A (EuclideanSpace.single i (1:ℂ)) j = 0 := by
        apply h
        intro l hl
        rw [EuclideanSpace.single_apply,if_neg]
        intro e
        subst l
        exact hk ((dist_comm _ _).le.trans hl)
      rw [hw,inner_zero_left]
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using he

#print axioms XuGap.SharpLow.Propagates
#print axioms XuGap.SharpLow.Propagates.mono
#print axioms XuGap.SharpLow.propagation_zero
#print axioms XuGap.SharpLow.propagation_id
#print axioms XuGap.SharpLow.Propagates.add
#print axioms XuGap.SharpLow.Propagates.sub
#print axioms XuGap.SharpLow.Propagates.scale
#print axioms XuGap.SharpLow.Propagates.comp
#print axioms XuGap.SharpLow.Propagates.adj

end XuGap.SharpLow
