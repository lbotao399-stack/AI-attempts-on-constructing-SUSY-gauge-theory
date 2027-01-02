import YM.CF.Hype.Face
import YM.CF.Hype.Peak
import ActualSameTagHero
import ActualEvenDegreeTwo

/-! Actual same-tag flat aggregation: full input rock pair AND source
support pair reversal gives skew of the complete owner coefficient.
Individual paths are not assumed skew. Candidate Lean source. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Filter Metric Finset Fock Pastry Scree Skye Cube Lat
open Hake Haro Urn Matrix SU RG Eire Stilo Prism
open scoped BigOperators Matrix Classical
variable {N P B:Side}{S:StepData (Domain N B) (Domain P B)}
variable {G:Ratio (mid N B) (mid P B)}{t:ℝ}
variable (T:Rill.Arch G t)(W:Meter TailB G t)(p:0<t)(ky:ℕ)
variable (F:InkD (mid P B))(X:Support (Domain P B))(A O:Ride S)
variable (u0:Ket SU.Aux)(hu0:‖u0‖=1)(b:Bool)
variable (J:Finset (Support (Domain P B)×Support (Domain P B)))

def heatSame (Y Z:Support (Domain P B))(r s:Rock (mid P B))(i j:Rock (mid N B)):Op Slot:=
  if A⊔mark_l S ky Y⊔mark_l S ky Z=O then
    lyricSameMat T W p b r s F 1 Y Z i j else 0
def turnSame (r s:Rock (mid P B))(i j:Rock (mid N B)):Op Slot:=
  ∑ a∈J,heatSame (S:=S) T W p ky F A O b a.1 a.2 r s i j
def wavySame (i j:Rock (mid N B)):Op Slot:=
  ∑ r∈hue_I X,∑ s∈hue_I X,turnSame (S:=S) T W p ky F A O b J r s i j
def carsSame (i j:Rock (mid N B))(U:Pane (mid N B))(A':Op Slot):FC (Dwell (mid N B)):=
  lineSame b i j (taxiSame u0 b U i j A')

lemma taxiSame_linear (i j:Rock (mid N B))(U:Pane (mid N B))(c:ℂ)(A':Op Slot):
    taxiSame u0 b U i j (c • A') = c • taxiSame u0 b U i j A' := by
  unfold taxiSame turnTrue turnFalse unturnTrue unturnFalse Haro.taxi
  cases b <;> simp [Matrix.smul_mul,Matrix.mul_smul]
lemma carsSame_sum {I:Type*}(i j:Rock (mid N B))(U:Pane (mid N B))
    (L:Finset I)(K:I→Op Slot):
    (∑ a∈L,carsSame u0 b i j U (K a))=
      carsSame u0 b i j U (∑ a∈L,K a) := by
  unfold carsSame taxiSame turnTrue turnFalse unturnTrue unturnFalse Haro.taxi lineSame
  cases b <;> simp only [if_true,if_false,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.sum_apply,Finset.mul_sum,sum_smul] <;>
    simp_rw [Finset.sum_comm (s:=L)] <;> rfl
lemma taxiSame_one (i j:Rock (mid N B))(A':Op Slot):
    taxiSame u0 b 1 i j A'=A' := by
  rw [Haro.SameTag.taxi_path u0 hu0]
  have he(i:Seat (mid N B))(w:Lattice.Walk):travel (1:Pane (mid N B)) i w=1:=by
    induction w generalizing i with
    | nil=>rfl
    | cons a z ih=>rw [travel,ih];simp [Step.read]
  rw [he]
  cases b <;> simp [Haro.SameTag.rightArm,mater]

lemma thawSame (U:Pane (mid N B)):
    (∑ r∈hue_I X,∑ s∈hue_I X,∑ a∈J,
      bornSame (S:=S) T W p ky b r s F A a.1 a.2 u0 U O)=
    ∑ i:Rock (mid N B),∑ j:Rock (mid N B),
      carsSame u0 b i j U (wavySame (S:=S) T W p ky F X A O b J i j) := by
  unfold bornSame wavySame turnSame
  simp_rw [Finset.sum_apply,←carsSame_sum]
  simp_rw [Finset.sum_comm (s:=(univ:Finset (Rock (mid N B))))]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro a _
  unfold heatSame carsSame lineSame
  simp_rw [Pi.single_apply]
  split_ifs
  · rfl
  · unfold taxiSame turnTrue turnFalse unturnTrue unturnFalse Haro.taxi
    cases b <;> simp

lemma lyric_reverse (r s:Rock (mid P B))(i j:Rock (mid N B))
    (Y Z:Support (Domain P B)):
    (lyricSameMat T W p b r s F 1 Y Z i j)ᵀ =
      -lyricSameMat T W p b s r F 1 Z Y j i := by
  ext a d
  unfold lyricSameMat lyricSame pairEntry
  simp only [Matrix.of_apply,Matrix.transpose_apply]
  rw [sum_comm]
  simp_rw [←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [Prism.SameTag.pair_reverse]
  ring

lemma wavySkew (hs:∀ a:Support (Domain P B)×Support (Domain P B),
    a∈J↔(a.2,a.1)∈J)(i j:Rock (mid N B)):
    (wavySame (S:=S) T W p ky F X A O b J i j)ᵀ =
      -wavySame (S:=S) T W p ky F X A O b J j i := by
  unfold wavySame turnSame
  simp_rw [Matrix.transpose_sum,←Finset.sum_neg_distrib]
  rw [sum_comm (s:=hue_I X) (t:=hue_I X)]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  apply sum_bij (fun a _=>(a.2,a.1))
  · intro a ha; exact (hs a).mp ha
  · intro a _ q _ he;exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro a ha;exact ⟨(a.2,a.1),(hs a).mp ha,rfl⟩
  · intro a _
    unfold heatSame
    have he:A⊔mark_l S ky a.1⊔mark_l S ky a.2=
        A⊔mark_l S ky a.2⊔mark_l S ky a.1:=by ac_rfl
    rw [he]
    split_ifs
    · exact lyric_reverse T W p F b s r i j a.2 a.1
    · simp

-- The original γl is symmetric; no alteration of the selected owner.
lemma originalSupportSym (x:ℝ)(a:Support (Domain P B)×Support (Domain P B)):
    a∈γl x (Domain P B)↔(a.2,a.1)∈γl x (Domain P B):=by
  simp [γl,mem_product,and_comm]
end YM.CF.Oath.SameTag
