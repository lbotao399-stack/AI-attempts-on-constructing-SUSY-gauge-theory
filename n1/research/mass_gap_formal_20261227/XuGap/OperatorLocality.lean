import XuGap.Preparations
import XuGap.LocalVariation

/-!
# The graded locality and Ward hypotheses on generating fields

Ordinary locality of even bounded observations is expressed against
closed generators. The odd Ward identity is required on compact
field smears only. Its range can include a finite linear combination
of local smears, including smearings by differentiated tests.
-/
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {R : UnitResolution H} {F : ContinuumFields R ι}

def EvenAt (F : ContinuumFields R ι) (O : Set Momentum) (X : H →L[ℂ] H) :=
  LocalEven (F.tests O false) X

def OperatorLocality (F : ContinuumFields R ι) : Prop :=
  ∀ O V : Set Momentum, apart O V → ∀ X, EvenAt F O X → GraphComm R.dense (F.fields V) X

def WardLocality (F : ContinuumFields R ι) : Prop :=
  ∀ (z : ℂ) (V : Set Momentum) (i : ι) (f : SpaceTest),
    HasCompactSupport (⇑f : Momentum → ℂ) → tsupport f ⊆ V →
    gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i) ∈
      Submodule.span ℂ (CoreField.act '' F.fields V)

variable {O V : Set Momentum} {X Y : H →L[ℂ] H} {a : Module.End ℂ R.smooth}

theorem EvenAt.observed (h : EvenAt F O X) : X ∈ F.observations O :=
  (even_iff_observed.mp h).1

theorem EvenAt.of_parity {b : Bool} (h : LocalEven (F.tests O b) X) : EvenAt F O X :=
  even_iff_observed.mpr (even_iff_observed.mp h)

theorem EvenAt.mono (h : EvenAt F O X) (hs : O ⊆ V) : EvenAt F V X :=
  even_iff_observed.mpr ⟨F.isotony hs h.observed,(even_iff_observed.mp h).2⟩

theorem OperatorLocality.commute (l : OperatorLocality F) (h : apart O V)
    (hx : EvenAt F O X) (hy : Y ∈ F.observations V) : Commute X Y :=
  (show Commute Y X from ContinuousLinearMap.ext
    (hy X (l _ _ h _ hx))).symm

theorem GraphComm.on_core {D : Submodule ℂ H} {d : Dense (D : Set H)}
    {M : Set (CoreField D)} {A : Module.End ℂ D}
    (hc : GraphComm d M X) (ha : ∀ x : D, X x = A x) (B : CoreField D) (hb : B ∈ M) :
    Commute A B.act := by
  apply LinearMap.ext
  intro v
  have h := (hc B hb).1 _ _ (B.closure_act d v)
  rw [ha,ha] at h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply d.eq_zero_of_inner_left (𝕜 := ℂ)
  intro x
  change ⟪(A (B.act v) : H) - (B.act (A v) : H),(x : H)⟫_ℂ = _
  rw [inner_sub_left,sub_eq_zero]
  exact (B.closure_back d x _ _ h).trans
    (B.closure_back d x _ _ (B.closure_act d (A v))).symm

theorem OperatorLocality.generators (l : OperatorLocality F) (w : WardLocality F)
    (h : apart O V) (hx : EvenAt F O X) (ha : ∀ x : R.smooth, X x = a x) (z : ℂ) :
    CommutesWithWard F.grade (F.fields V) (F.susy.spin z) a := by
  have hc := (l _ _ h _ hx).on_core ha
  rintro B ⟨i,f,hf,hs,rfl⟩
  refine ⟨F.parity i,F.odd_even i f,hc _ ⟨i,f,hf,hs,rfl⟩,?_⟩
  have hh := w z V i f hf hs
  generalize gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i) = T at hh ⊢
  induction hh using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨B,hb,rfl⟩ := hA
    exact hc B hb
  | zero => exact Commute.zero_right _
  | add _ _ _ _ hy hz => exact hy.add_right hz
  | smul c y _ hy =>
    change a * (c • y) = (c • y) * a
    rw [mul_smul_comm,smul_mul_assoc,hy.eq]

#print axioms XuGap.EvenAt.observed
#print axioms XuGap.EvenAt.of_parity
#print axioms XuGap.EvenAt.mono
#print axioms XuGap.OperatorLocality.commute
#print axioms XuGap.GraphComm.on_core
#print axioms XuGap.OperatorLocality.generators

end XuGap
