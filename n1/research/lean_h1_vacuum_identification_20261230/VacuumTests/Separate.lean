import VacuumTests.Cyclic
import VacuumTests.Algebra
import XuGap.ApartRegions

/-! The vacuum separates all local homogeneous polynomials. A single distant open ball suffices for every word in the detector family. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

variable {p : Bool} {A : Module.End ℂ J.resolution.smooth}

theorem exterior_ball {K : Set Momentum} (hk : IsCompact K) :
    ∃ O : Set Momentum, IsOpen O ∧ O.Nonempty ∧ apart O K := by
  obtain ⟨j,hj⟩ := (apart_ray zero_lt_one
    (isCompact_singleton (x := (0:Momentum))) hk).exists
  have h := hj 0 (mem_singleton _)
  rw [one_smul,add_zero,mul_one] at h
  exact ⟨ball (spaceRay j) 4,isOpen_ball,⟨_,mem_ball_self (by norm_num)⟩,
    apart_mono h ball_subset_closedBall Subset.rfl⟩

theorem zero_exterior {K O : Set Momentum} (h : apart O K)
    (ha : LocalPolynomial Z.fields K p A) (hv : A Z.fields.vacuum = 0)
    (w : List (Z.fields.fields O)) : A (word Z.fields O w) = 0 := by
  induction w with
  | nil => exact hv
  | cons B w hw =>
    obtain ⟨i,f,hf,hs,e⟩ := B.property
    have k : LocalPolynomial Z.fields O (Z.fields.parity i) (Z.fields.smear i f).act :=
      .basic i f hf hs
    have t := (k.spacelike ha h).swap
    unfold fieldExchange at t
    rw [word,e,← Module.End.mul_apply,t]
    split <;> simp [Module.End.mul_apply,hw]

theorem homogeneous_zero {W : Set Momentum}
    (ha : LocalPolynomial Z.fields W p A) (hv : A Z.fields.vacuum = 0) : A = 0 := by
  obtain ⟨K,hk,hm⟩ := has_compact ha
  obtain ⟨O,ho,hne,h⟩ := exterior_ball hk
  obtain ⟨B,hb⟩ := has_adjoint ha
  have bd (y) : B y = 0 := by
    apply Subtype.ext
    apply local_detector (Z := Z) ho hne
    intro w
    apply inner_eq_zero_symm.mp
    change ⟪word Z.fields O w,B y⟫_ℂ = 0
    rw [← hb,zero_exterior h hm hv,inner_zero_left]
  exact LinearMap.ext fun x => ext_inner_right ℂ fun y => by
    rw [hb,bd,LinearMap.zero_apply,inner_zero_left,inner_zero_right]

#print axioms XuGap.VacuumTests.exterior_ball
#print axioms XuGap.VacuumTests.zero_exterior
#print axioms XuGap.VacuumTests.homogeneous_zero

end XuGap.VacuumTests
