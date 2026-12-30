import Recovered.Scalar
import Recovered.Labels

/-! Conjugate the actual coefficient labels before exponentiation. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
variable {n k : ℕ} [NeZero n] {a b r t u : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
variable {T : RootedRoster k a} {z : T.M → LoopSlot n}
variable {S : RootedRoster 2 a}
variable {R : Scalar S n}

def Scalar.paired (R : Scalar S n) : Prop :=
  ∀ x y, ∃ e : S.L ≃ S.L, ∀ l,
    star (S.F.coefficient x y l) = S.F.coefficient x y (e l) ∧
    ((S.F.marks x y l).map R.mark).Perm ((S.F.marks x y (e l)).map R.mark)

theorem scalar_real_entry (h : R.paired) (A : Config n) (x y : S.X) :
    star (S.F.read (sample A R.mark) x y) = S.F.read (sample A R.mark) x y := by
  obtain ⟨e,t⟩ := h x y
  rw [Family.read,tsum_star]
  refine Eq.trans ?_ (e.tsum_eq _)
  apply tsum_congr
  intro l
  have v := ((t l).2.map (LoopSlot.read A)).prod_eq
  simp only [List.map_map,Function.comp_def] at v
  rw [eval,eval,star_mul,word_real (mark_real A R.mark),(t l).1,mul_comm]
  exact congrArg (fun w => S.F.coefficient x y (e l)*w) v

theorem scalar_real (h : R.paired) (A : Config n) :
    ((R.action A).re:ℂ) = R.action A := by
  apply Complex.conj_eq_iff_re.mp
  change star (R.action A) = _
  letI := S.finite
  simp only [Scalar.action,Scalar.root,star_sum,scalar_real_entry h A]

theorem scalar_positive (h : R.paired) (A : Config n) :
    Complex.exp (-R.action A) = (Real.exp (-(R.action A).re):ℂ) ∧
    0 < (Complex.exp (-R.action A)).re := by
  have b : Complex.exp (-R.action A) = (Real.exp (-(R.action A).re):ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_neg,scalar_real h A]
  exact ⟨b,by rw [b,Complex.ofReal_re]; exact Real.exp_pos _⟩

#print axioms XuGap.MagneticGrid.Recovered.Scalar.paired
#print axioms XuGap.MagneticGrid.Recovered.scalar_real_entry
#print axioms XuGap.MagneticGrid.Recovered.scalar_real
#print axioms XuGap.MagneticGrid.Recovered.scalar_positive

end XuGap.MagneticGrid.Recovered
end
