import XuGap.LocalReadings
import XuGap.ApartRegions

/-!
# Distant action on preparations in the common smooth domain

Keep a second word for the parity signs when a fixed field is
commuted through the preparation. The support of a sum can be
enlarged before taking the limit along the spacelike ray.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : UnitResolution H} {F : ContinuumFields R ι} {i : ι}
    {A B U V : CoreField R.smooth}

def DistantWord (F : ContinuumFields R ι) (i : ι) (A B : CoreField R.smooth) : Prop :=
  ∃ K : Set Momentum, IsCompact K ∧ ∀ g : SpaceTest, HasCompactSupport ⇑g →
    apart (tsupport g) K → (F.smear i g).act * A.act = B.act * (F.smear i g).act

theorem DistantWord.plus (a : DistantWord F i A B) (b : DistantWord F i U V) :
    DistantWord F i (A.plus U) (B.plus V) := by
  obtain ⟨K,hk,f⟩ := a
  obtain ⟨L,hl,u⟩ := b
  refine ⟨K ∪ L,hk.union hl,fun g hg h => ?_⟩
  simp only [CoreField.plus,mul_add,add_mul,
    f g hg (apart_mono h Subset.rfl subset_union_left),
    u g hg (apart_mono h Subset.rfl subset_union_right)]

theorem DistantWord.smul (a : DistantWord F i A B) (c : ℂ) :
    DistantWord F i (A.scaled c) (B.scaled c) := by
  obtain ⟨K,hk,f⟩ := a
  refine ⟨K,hk,fun g hg h => ?_⟩
  simp only [CoreField.scaled,mul_smul_comm,smul_mul_assoc,f g hg h]

theorem DistantWord.product (a : DistantWord F i A B) (b : DistantWord F i U V) :
    DistantWord F i (A.product U) (B.product V) := by
  obtain ⟨K,hk,f⟩ := a
  obtain ⟨L,hl,u⟩ := b
  refine ⟨K ∪ L,hk.union hl,fun g hg h => ?_⟩
  simp only [CoreField.product]
  rw [← mul_assoc,f g hg (apart_mono h Subset.rfl subset_union_left),mul_assoc,
    u g hg (apart_mono h Subset.rfl subset_union_right),mul_assoc]

theorem distant_generator (i : ι) (a : A ∈ F.fields univ) :
    ∃ B, DistantWord F i A B := by
  obtain ⟨j,f,hf,_,rfl⟩ := a
  let c : ℂ := if F.parity i && F.parity j then -1 else 1
  refine ⟨(F.smear j f).scaled c,tsupport f,hf,fun g hg h => ?_⟩
  rw [F.localPair i j g f hg hf h]
  simp only [CoreField.scaled,c,smul_mul_assoc]
  cases hi : F.parity i <;> cases hj : F.parity j <;>
    simp only [Bool.and_true,Bool.and_false,Bool.false_eq_true,if_true,if_false,
      one_smul,neg_one_smul]
  exact (neg_one_smul ℂ _).symm

#print axioms XuGap.DistantWord.plus
#print axioms XuGap.DistantWord.smul
#print axioms XuGap.DistantWord.product
#print axioms XuGap.distant_generator

end XuGap
