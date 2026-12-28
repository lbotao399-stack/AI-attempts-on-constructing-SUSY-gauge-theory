import XuGap.ActualSmoothedEffectLocalCore
import XuGap.ActualShiftedPairAt
import XuGap.LocalVariation
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (D : Submodule ℂ H)
omit [CompleteSpace H] in
theorem actualGraph_stable_to_preserves (F G : Module.End ℂ D)
    (hd : Dense (D:Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (R : H →L[ℂ] H) (hr : (actualFieldGraph D F G hd h).Stable R R) :
    PreservesGraph R F := by
  intro u hu
  have h1 := actualRawGraph_to_L2 D F u hu
  have h2 := hr u.1 u.2 h1
  exact actualL2Graph_to_raw D F (graphPair (R u.1) (R u.2)) h2

def actualCoreField (F G : Module.End ℂ D)
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ) : CoreField D :=
  ⟨F,G,h⟩

omit [CompleteSpace H] in
theorem actualCoreField_closure (F G : Module.End ℂ D) (hd : Dense (D:Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ) :
    (actualCoreField D F G h).closure hd = actualFieldGraph D F G hd h := rfl

variable (T : JointSpectrum H)
def actualCoreRoster {K L : Module.End ℂ T.resolution.smooth}
    (s : ℝ) (g : TimeTest)
    (Z : ∀ b : ℝ, ActualShiftedPairAt T K L ((b*s) • axis 0)) :
    Set (CoreField T.resolution.smooth) :=
  {M | ∃ b : ℝ, g b ≠0 ∧ M=actualCoreField T.resolution.smooth (Z b).act (Z b).adj (Z b).formal}

theorem actualLocalCore_observed {K L : Module.End ℂ T.resolution.smooth}
    (s : ℝ) (g : TimeTest)
    (Z : ∀ b : ℝ, ActualShiftedPairAt T K L ((b*s) • axis 0))
    (a : Module.End ℂ T.resolution.smooth) (A : H →L[ℂ] H)
    (ha : ∀ x : T.resolution.smooth, A x=a x)
    (h : LocalCore (actualShiftedFieldRoster T g (fun b => (Z b).act)) a) :
    Observed T.resolution.dense (actualCoreRoster T s g Z) A := by
  obtain ⟨U,hU,hAgree⟩ := h
  have hEq : U=A := by
    apply ContinuousLinearMap.ext
    intro x
    have hc : IsClosed {y : H | U y=A y} := isClosed_eq U.continuous A.continuous
    apply closure_minimal _ hc (T.resolution.dense x)
    intro y hy
    exact (hAgree ⟨y,hy⟩).trans (ha ⟨y,hy⟩).symm
  rw [← hEq]
  intro R hR x
  have hComm := hU R (fun F hF => ?_)
  · exact (DFunLike.congr_fun hComm.eq x).symm
  · obtain ⟨b,hb,rfl⟩ := hF
    have hmem : actualCoreField T.resolution.smooth (Z b).act (Z b).adj (Z b).formal ∈
      actualCoreRoster T s g Z := ⟨b,hb,rfl⟩
    obtain ⟨h1,h2⟩ := hR _ hmem
    rw [actualCoreField_closure] at h1 h2
    exact ⟨actualGraph_stable_to_preserves T.resolution.smooth _ _ T.resolution.dense _ R h1,
      actualGraph_stable_to_preserves T.resolution.smooth _ _ T.resolution.dense _ _ h2⟩

variable (G : Superalgebra T.resolution.smooth) (grade : Grading T.resolution.smooth)
theorem actualWardPair_localRoster {r K : ℝ}
    (A B : LocalReading G grade r K) (z : ℂ)
    {F Fadj : Module.End ℂ T.resolution.smooth}
    (s : ℝ) (f : TimeTest) (Z : ∀ b : ℝ, ActualShiftedPairAt T F Fadj ((b*s) • axis 0))
    (hB : LocalCore (actualShiftedFieldRoster T f (fun b => (Z b).act)) B.act)
    (hWard : ∀ b, f b ≠0 → ∃ p : Bool,
      (grade.core*(Z b).act = if p then -((Z b).act*grade.core) else (Z b).act*grade.core) ∧
      Commute A.act (Z b).act ∧ Commute A.act (gradedAction (G.spin z) p (Z b).act))
    (hderiv : Commute (oddDiff (G.spinP z) A.act) B.act) : WardPair A B z := by
  refine ⟨⟨actualCoreRoster T s f Z,actualLocalCore_observed T s f Z B.act B.op B.agrees hB,?_⟩,hderiv⟩
  intro C hC
  obtain ⟨b,hb,rfl⟩ := hC
  obtain ⟨p,hp,h1,h2⟩ := hWard b hb
  refine ⟨p,?_,h1,?_⟩
  · intro x
    have he := DFunLike.congr_fun hp x
    cases p
    · simpa [actualCoreField,Grading.output,Grading.core] using (congrArg Subtype.val he).symm
    · have he' : (grade.core ((Z b).act x):H) = -((Z b).act (grade.core x):H) := congrArg Subtype.val he
      change ((Z b).act (grade.core x):H)= -grade.sign ((Z b).act x)
      rw [← show (grade.core ((Z b).act x):H)=grade.sign ((Z b).act x) from rfl,he',neg_neg]
  · cases p <;> simpa [actualCoreField,gradedDiff,gradedAction_even,gradedAction_odd,oddDiff] using h2

#print axioms XuGap.actualGraph_stable_to_preserves
#print axioms XuGap.actualCoreField_closure
#print axioms XuGap.actualLocalCore_observed
#print axioms XuGap.actualWardPair_localRoster
end XuGap
