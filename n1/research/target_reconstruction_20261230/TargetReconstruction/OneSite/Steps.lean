import TargetReconstruction.Statements.OneSite
import TargetReconstruction.TargetCutoffs.Step

/-! # Commuting translations and induction on lattice sites -/

namespace TargetReconstruction.OneSite
open Paper
noncomputable section

variable {N : ℕ+} {V : Type} [AddCommGroup V] [Module ℂ V]

lemma parTwice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  change (o.rot (-1,-1) * o.rot (-1,-1)) v = v
  rw [← map_mul, show ((-1,-1) : SL2 × SL2) * (-1,-1) = 1 by ext <;> simp, map_one]
  rfl

lemma siteInduction (p : Lattice N → Prop) (zero : p 0)
    (step : ∀ x μ, p x → p (x + unitStep μ)) (x : Lattice N) : p x := by
  have add (y : Lattice N) (μ : Fin 4) (hy : p y) (k : ℕ) : p (y + k • unitStep μ) := by
    induction k with
    | zero => simpa using hy
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact step _ μ ih
  have aux (s : Finset (Fin 4)) : p (∑ i ∈ s, (x i).val • unitStep i) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih => rw [Finset.sum_insert hi, add_comm]; exact add _ _ ih _
  have e : (∑ i, (x i).val • (unitStep i : Lattice N)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [unitStep, nsmul_eq_mul]
    · intro i _ hi
      simp [unitStep, Ne.symm hi]
    · simp
  exact e ▸ aux Finset.univ

abbrev Obs (N : ℕ+) := GaugeField (N*2) → Grassmann N

def shift (N : ℕ+) (μ : Fin 4) : Module.End ℂ (Obs N) where
  toFun := stepObservable μ
  map_add' _ _ := funext fun _ => map_add (stepGluino μ) _ _
  map_smul' _ _ := funext fun _ => map_smul (stepGluino μ) _ _

def parity (N : ℕ+) : Module.End ℂ (Obs N) where
  toFun O U := gluinoParity (O U)
  map_add' _ _ := funext fun _ => map_add gluinoParity _ _
  map_smul' _ _ := funext fun _ => map_smul gluinoParity _ _

lemma parity_sq : parity N * parity N = 1 := by
  have e : (gluinoParity (N := N)).comp gluinoParity = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [gluinoParity]
  apply LinearMap.ext
  intro O
  funext U
  exact DFunLike.congr_fun e (O U)

lemma shift_parity (μ : Fin 4) : Commute (shift N μ) (parity N) := by
  have e : (stepGluino (N := N) μ).comp gluinoParity = gluinoParity.comp (stepGluino μ) := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [gluinoParity, stepGluino]
  apply LinearMap.ext
  intro O
  funext U
  exact DFunLike.congr_fun e (O (stepLinks μ U))

open Classical in
def sign (μ : Fin 4) (x : Lattice N) : ℂ := if AtSeam μ x then -1 else 1

lemma shift_generator (μ : Fin 4) (x : Lattice N) (a : Fin 4 × Fin 3) :
    stepGluino μ (gluino (x, a)) = sign μ x • gluino (x + unitStep μ, a) := by
  classical
  unfold stepGluino gluino
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  funext q
  change sign μ (q.1 - unitStep μ) * (Pi.single (x,a) 1 : Component N → ℂ) (q.1 - unitStep μ, q.2) =
    sign μ x * (Pi.single (x + unitStep μ, a) 1 : Component N → ℂ) q
  by_cases h : q = (x + unitStep μ, a)
  · subst q; simp
  · have hn : (q.1 - unitStep μ, q.2) ≠ (x,a) := by
      intro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact h (by rw [sub_add_cancel])
    rw [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne h, mul_zero, mul_zero]

private lemma sign_step {μ ν : Fin 4} (h : μ ≠ ν) (x : Lattice N) :
    sign μ (x + unitStep ν) = sign μ x := by
  simp [sign, AtSeam, unitStep, h]

lemma shift_comm (μ ν : Fin 4) : Commute (shift N μ) (shift N ν) := by
  by_cases h : μ = ν
  · subst ν; exact Commute.refl _
  have e : (stepGluino (N := N) μ).comp (stepGluino ν) = (stepGluino ν).comp (stepGluino μ) := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℂ (Component N)).ext
    rintro ⟨x,a⟩
    rw [Pi.basisFun_apply]
    change stepGluino μ (stepGluino ν (gluino (x,a))) = stepGluino ν (stepGluino μ (gluino (x,a)))
    simp only [shift_generator, map_smul, sign_step h, sign_step (Ne.symm h)]
    rw [smul_comm, add_right_comm]
  have links (U : GaugeField (N*2)) : stepLinks ν (stepLinks μ U) = stepLinks μ (stepLinks ν U) := by
    funext p
    simp only [stepLinks]
    congr 2
    ac_rfl
  apply LinearMap.ext
  intro O
  funext U
  change stepGluino μ (stepGluino ν (O (stepLinks ν (stepLinks μ U)))) = stepGluino ν (stepGluino μ (O (stepLinks μ (stepLinks ν U))))
  rw [links]
  exact DFunLike.congr_fun e _

open Classical in
lemma fieldNext {o : Ops V} (F : SiteFields o N) (μ : Fin 4) (x : Lattice N) (v : V) :
    F.φ v (x + unitStep μ) = shift N μ (F.φ (if AtSeam μ x then o.par v else v) x) := by
  funext U
  change _ = stepGluino μ (F.φ _ x (stepLinks μ U))
  rw [F.step]
  split <;> simp [parTwice]

end
end TargetReconstruction.OneSite
