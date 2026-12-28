import XuGap.StressSystem

/-!
# Translation action at every radius greater than the probe radius
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)


theorem hookAxis_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (j : HookIdx) (P : HookIdx → M) :
    ∑ k, hookAxis j k • P k = (if j = 0 then P j else -P j) := by
  simp only [hookAxis,ite_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,hookSign,neg_smul,one_smul]

variable {F} {i : TripleIndex → ι} (W : StressSystem F i)

include W in
theorem StressSystem.local_action (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g)
    {t r : ℝ} (hk : tsupport g ⊆ localCone t) (ht : t < r) (hr : 0 < r) (j : HookIdx) :
    probeWord (F.smear a g).act (F.localCharge i j r) =
      probeWord (F.smear a g).act (F.susy.P j) := by
  have hs : apart (hookShell r) (tsupport g) :=
    fun x hx y hy => hookShell_apart ht x hx y (hk hy)
  let P := fun k => probeWord (F.smear a g).act (F.raisedP k)
  let D := fun p => (probeWord (F.smear a g).act).comp (F.tensors i p)
  have h : hookCharge D (hookAxis j) r = ∑ k, hookAxis j k • P k := by
    have e := (W.weak a g hg).to_ordinary hr hs (hookAxis j)
    simp only [fixed_stress (W.stress_law a g hg) hr hk ht] at e
    unfold hookCharge
    simp only [Fintype.sum_prod_type,hookComponent,map_smul,← hookTest_scale hr]
    exact e
  unfold ContinuumFields.localCharge hookCharge
  rw [map_sum]
  refine h.trans ((hookAxis_sum j P).trans ?_)
  by_cases hj : j = 0 <;> simp only [P,ContinuumFields.raisedP,hj,if_true,if_false,
    map_neg,neg_neg]

include W in
theorem StressSystem.local_commute (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g)
    {t r : ℝ} (hk : tsupport g ⊆ localCone t) (ht : t < r) (hr : 0 < r) (j : HookIdx) :
    Commute (F.localCharge i j r - F.susy.P j) (F.smear a g).act := by
  have h := W.local_action a g hg hk ht hr j
  rw [← sub_eq_zero,← map_sub,probeWord_apply] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)

#print axioms XuGap.hookAxis_sum
#print axioms XuGap.StressSystem.local_action
#print axioms XuGap.StressSystem.local_commute

end XuGap
