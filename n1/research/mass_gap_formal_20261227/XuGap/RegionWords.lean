import XuGap.OddLocalPair
import XuGap.TimeWord

/-!
# Graded locality of arbitrary compact words in a bounded region

The two words can have different lengths and disconnected supports.
The identity is kept to permit centering at either site.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H}
    {F : ContinuumFields R ι} {O V : Set Momentum}
    {A B : Module.End ℂ R.smooth} {p q : Bool}

inductive RegionWord (F : ContinuumFields R ι) (O : Set Momentum) :
    Bool → Module.End ℂ R.smooth → Prop
  | unit : RegionWord F O false 1
  | test (i : ι) (f : SpaceTest) (hc : HasCompactSupport ⇑f) (hs : tsupport f ⊆ O) :
      RegionWord F O (F.parity i) (F.smear i f).act
  | product {i j : Bool} {a b : Module.End ℂ R.smooth} :
      RegionWord F O i a → RegionWord F O j b → RegionWord F O (xor i j) (a*b)

theorem gradePhase_left (i j k : Bool) :
    gradePhase (xor i j) k = gradePhase j k * gradePhase i k := by
  cases i <;> cases j <;> cases k <;> norm_num [gradePhase]

theorem gradePhase_right (i j k : Bool) :
    gradePhase i (xor j k) = gradePhase i j * gradePhase i k := by
  cases i <;> cases j <;> cases k <;> norm_num [gradePhase]

theorem RegionWord.test_exchange (h : apart O V) (i : ι) (f : SpaceTest)
    (hc : HasCompactSupport ⇑f) (hs : tsupport f ⊆ O) (b : RegionWord F V q B) :
    (F.smear i f).act * B = gradePhase (F.parity i) q • (B * (F.smear i f).act) := by
  induction b with
  | unit => simp [gradePhase]
  | test j g hg ht =>
    rw [F.localPair i j f g hc hg (apart_mono h hs ht)]
    cases F.parity i <;> cases F.parity j <;> simp [gradePhase]
    exact (neg_one_smul ℂ _).symm
  | product _ _ hx hy =>
    rw [← mul_assoc,hx,smul_mul_assoc,mul_assoc,hy,mul_smul_comm,
      gradePhase_right,mul_smul,mul_assoc]

theorem RegionWord.exchange (h : apart O V) (a : RegionWord F O p A)
    (b : RegionWord F V q B) : A * B = gradePhase p q • (B*A) := by
  induction a with
  | unit => simp [gradePhase]
  | test i f hc hs => exact b.test_exchange h i f hc hs
  | product _ _ hx hy =>
    rw [mul_assoc,hy,mul_smul_comm,← mul_assoc,hx,smul_mul_assoc,
      gradePhase_left,mul_smul,mul_assoc]

def CoreField.inRegion (F : ContinuumFields R ι) (O : Set Momentum) (p : Bool)
    (a : CoreField R.smooth) : Prop := RegionWord F O p a.act ∧ RegionWord F O p a.back

variable {a b : CoreField R.smooth}

theorem CoreField.inRegion.product (ha : a.inRegion F O p) (hb : b.inRegion F O q) :
    (a.product b).inRegion F O (xor p q) := by
  refine ⟨.product ha.1 hb.1,?_⟩
  rw [Bool.xor_comm]
  exact .product hb.2 ha.2

theorem CoreField.inRegion.locality (h : apart O V)
    (ha : a.inRegion F O true) (hb : b.inRegion F V true) (v : R.smooth) :
    ⟪(a.act v : H),(b.act v : H)⟫_ℂ + ⟪(b.back v : H),(a.back v : H)⟫_ℂ = 0 := by
  have he : a.back * b.act = -(b.act * a.back) := by
    exact (ha.2.exchange h hb.1).trans (neg_one_smul ℂ (b.act * a.back))
  rw [a.formal,show ⟪(b.back v : H),(a.back v : H)⟫_ℂ =
    ⟪(v : H),(b.act (a.back v) : H)⟫_ℂ from b.reverse.formal _ _,
    ← Module.End.mul_apply,he,LinearMap.neg_apply,Submodule.coe_neg,inner_neg_right,
    Module.End.mul_apply,neg_add_cancel]

#print axioms XuGap.gradePhase_left
#print axioms XuGap.gradePhase_right
#print axioms XuGap.RegionWord.test_exchange
#print axioms XuGap.RegionWord.exchange
#print axioms XuGap.CoreField.inRegion.product
#print axioms XuGap.CoreField.inRegion.locality

end XuGap
