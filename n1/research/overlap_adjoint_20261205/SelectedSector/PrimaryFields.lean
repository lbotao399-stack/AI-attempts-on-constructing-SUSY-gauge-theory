import SelectedSector.PrimaryParity
import SelectedSector.Tags
import SelectedSector.Words

/-! Same physical vacuum and same energy resolution. This definition
constructs the actual continuum fields record and both tagged
Operators (8) actions directly from the positive-time observations. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)
variable [Countable J]

def Primary.fields : ContinuumFields S.resolution (Bool × W) where
  susy := R.K.physicalLower S
  grade := R.grade
  vacuum := R.Ω
  normalized := R.normalized
  evenVacuum := congrArg Subtype.val R.even
  oddQ i := (R.lower_odd i).1
  oddBar i := (R.lower_odd i).2
  parity := Prod.fst
  conjugate i := (i.1,R.flip i.1 i.2)
  involutive i := Prod.ext rfl (R.involutive i.1 i.2)
  same _ := rfl
  form i := originalU06PointForm851 (R.M i)
  adjoint i := originalU06Read_adjoint851 _ _ (R.adjoint i)
  smear i := originalU06ActualCoreField851 _ _ (R.adjoint i)
  sample i f _ := originalU06ActualSmear_sample851 (R.M i) f
  odd_even i f := Signed.homogeneous (R.signed i.1 i.2 f)
  localPair i j f g hf hg hfg := (R.swap ⟨i,f,hf⟩ ⟨j,g,hg⟩ hfg).locality

def Primary.tags :
    Tags R.fields (originalFZLowerQ851 R.bar R.lam R.c) (originalFZLowerBar851 R.q R.c) where
  K := originalU11ActualOperators8Labels851 R.fields R.G rfl R.smear (fun _ _ _ => rfl)
    (fun _ => rfl) R.q R.bar R.lam R.c (fun i f p w _ => R.q_action i f p w)
      (fun i f p w _ => R.bar_action i f p w)
  R f := R.smear f.val
  read _ _ _ := rfl
  parity _ := rfl
  hq _ _ _ := rfl
  hb _ _ _ := rfl

theorem Primary.translates : Translates S R.fields := by
  intro i f _ y v
  exact (originalU06ActualSmear_shift851 (R.M i) y f (actualTestShift y f)
    (fun x => by rw [actualTestShift_apply,add_sub_cancel_right]) v).symm

#print axioms XuGap.SelectedSector.Primary.fields
#print axioms XuGap.SelectedSector.Primary.tags
#print axioms XuGap.SelectedSector.Primary.translates
end XuGap.SelectedSector
