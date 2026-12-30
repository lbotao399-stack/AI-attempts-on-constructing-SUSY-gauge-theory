import SelectedSector.Shear
import XuGap.TensorLaw

/-! The ordinary real tensor action determines the polynomial
continuation on every vector of the physical point-field space. -/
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

theorem tensor_induction (D : TensorBasis V) {p : V → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (c : ℂ) v, p v → p (c • v))
    (pure : ∀ k u d, p (D.inject k (spinPairPower _ _ u d))) (v : V) : p v := by
  have h (k : D.L.copy) (x : D.space k) : p (D.inject k x) := by
    have hx : x ∈ Submodule.span ℂ (range fun a : WeylPair × WeylPair =>
        spinPairPower (D.L.undotted k) (D.L.dotted k) a.1 a.2) := by rw [spinPair_span]; trivial
    induction hx using Submodule.span_induction with
    | mem x e => obtain ⟨a,rfl⟩ := e; exact pure k _ _
    | zero => rwa [map_zero]
    | add _ _ _ _ e f => rw [map_add]; exact add _ _ e f
    | smul _ _ _ e => rw [map_smul]; exact smul _ _ e
  have hb (i : D.L.indices) : p (D.basis i) := by
    obtain ⟨k,j⟩ := i
    rw [←D.inject_unit]
    exact h _ _
  have sum (s : Finset D.L.indices) : p (∑ i ∈ s, (D.basis.repr v) i • D.basis i) := by
    classical
    induction s using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | @insert i s hi he => rw [Finset.sum_insert hi]; exact add _ _ (smul _ _ (hb i)) he
  exact (D.decompose v) ▸ sum (D.basis.repr v).support

def Extends (R : PointLorentz C B) (i : Bool) (v : V) (f : ℂ → ℂ → V) : Prop :=
  PolynomialLabel f ∧ ∀ z g, B.matrix g = elementary i z → f z (conj z) = R.act g v

variable (T : TensorLaw P D)

include T in
theorem extend (i : Bool) (v : V) : ∃ f, Extends R i v f := by
  apply tensor_induction D (p:=fun w => ∃ f, Extends R i w f) _ _ _ _ v
  · exact ⟨_,fixed_label 0,fun _ _ _ => (map_zero _).symm⟩
  · rintro x y ⟨f,hf,he⟩ ⟨g,hg,hr⟩
    exact ⟨_,hf.add hg,fun z k hk => by rw [he z k hk,hr z k hk,map_add]⟩
  · rintro c x ⟨f,hf,he⟩
    exact ⟨_,hf.smul (fixed_lines c),fun z k hk => by rw [he z k hk,map_smul]⟩
  intro k u d
  refine ⟨_,(paired_label i _ _ u d).apply (D.inject k),?_⟩
  intro z g hg
  rw [T.turn,hg,elementary_star]

variable {i : Bool} {v : V} {f g : ℂ → ℂ → V}

theorem Extends.unique (h : Extends R i v f) (k : Extends R i v g) : f = g := by
  funext x y
  apply h.1.identify k.1 _ x y
  intro z
  obtain ⟨a,e⟩ := B.full _ (elementary_det i z)
  exact (h.2 z a e).trans (k.2 z a e).symm

#print axioms XuGap.SelectedSector.tensor_induction
#print axioms XuGap.SelectedSector.Extends
#print axioms XuGap.SelectedSector.extend
#print axioms XuGap.SelectedSector.Extends.unique
end XuGap.SelectedSector
