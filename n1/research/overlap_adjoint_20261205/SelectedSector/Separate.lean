import SelectedSector.Extend

/-! The complexified action on one physical field. Uniqueness
gives linearity before restricting to a pure dotted shear. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {Z : ContinuumSector S L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace L] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {D : TensorBasis V}
variable (T : TensorLaw P D) (i : Bool)

def continued (x y : ℂ) : Module.End ℂ V where
  toFun v := (extend T i v).choose x y
  map_add' u v := by
    obtain ⟨h,e⟩ := (extend T i u).choose_spec
    obtain ⟨k,r⟩ := (extend T i v).choose_spec
    have a : Extends R i (u+v) (fun a b =>
        (extend T i u).choose a b + (extend T i v).choose a b) :=
      ⟨h.add k,fun z g hg => by dsimp only; rw [e z g hg,r z g hg,map_add]⟩
    exact congrFun (congrFun ((extend T i _).choose_spec.unique a) x) y
  map_smul' c v := by
    obtain ⟨h,e⟩ := (extend T i v).choose_spec
    have a : Extends R i (c • v) (fun a b => c • (extend T i v).choose a b) :=
      ⟨h.smul (fixed_lines c),fun z g hg => by dsimp only; rw [e z g hg,map_smul]⟩
    exact congrFun (congrFun ((extend T i _).choose_spec.unique a) x) y

theorem continued_ext (v : V) : Extends R i v (fun x y => continued T i x y v) :=
  (extend T i v).choose_spec

theorem continued_real {z : ℂ} {g : L} (e : B.matrix g = elementary i z) (v : V) :
    continued T i z (conj z) v = R.act g v := (continued_ext T i v).2 z g e

theorem continued_fixed (v : V) (h : ∀ g, R.act g v = v) (x y : ℂ) :
    continued T i x y v = v :=
  (continued_ext T i v).1.identify (fixed_label v) (fun z => by
    obtain ⟨g,e⟩ := B.full _ (elementary_det i z)
    exact ((continued_ext T i v).2 z g e).trans (h g)) x y

theorem continued_pure (k : D.L.copy) (u d : WeylPair) (x y : ℂ) :
    continued T i x y (D.inject k (spinPairPower _ _ u d)) =
      D.inject k (spinPairPower _ _ (elementary i x u) (elementary i y d)) := by
  apply (continued_ext T i _).1.identify ((paired_label i _ _ u d).apply (D.inject k)) _ x y
  intro z
  obtain ⟨g,e⟩ := B.full _ (elementary_det i z)
  rw [continued_real T i e,T.turn,e,elementary_star]

theorem continued_cancel (y : ℂ) (v : V) :
    continued T i 0 (-y) (continued T i 0 y v) = v := by
  apply tensor_induction D (p:=fun w => continued T i 0 (-y) (continued T i 0 y w) = w)
    _ _ _ _ v
  · simp
  · intro x z h k
    rw [map_add,map_add,h,k]
  · intro c x h
    rw [map_smul,map_smul,h]
  intro k u d
  rw [continued_pure,continued_pure,←Module.End.mul_apply (elementary i (-y)),
    elementary_mul,neg_add_cancel,elementary_zero,Module.End.one_apply,Module.End.one_apply,
    Module.End.one_apply]

def right_turn (y : ℂ) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinear (continued T i 0 y) (continued T i 0 (-y))
    (by ext v; simpa using continued_cancel T i (-y) v)
    (by ext v; exact continued_cancel T i y v)

#print axioms XuGap.SelectedSector.continued
#print axioms XuGap.SelectedSector.continued_ext
#print axioms XuGap.SelectedSector.continued_real
#print axioms XuGap.SelectedSector.continued_fixed
#print axioms XuGap.SelectedSector.continued_pure
#print axioms XuGap.SelectedSector.continued_cancel
#print axioms XuGap.SelectedSector.right_turn
end XuGap.SelectedSector
