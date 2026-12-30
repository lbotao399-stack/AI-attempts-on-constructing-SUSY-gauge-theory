import SelectedSector.Separate
import XuGap.SpecialTensor

/-! Continue the actual charge laws as actions on the transformed
vector. The two chiralities therefore retain the prescribed order of
composition and the two independent parameters. -/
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

theorem polar_eval {f : ℂ → ℂ → WeylPair}
    (h : ∀ i, OnLines (fun x y => f x y i)) {a : ℂ → ℂ → Fin 2 → V}
    (k : ∀ i, PolynomialLabel (fun x y => a x y i)) :
    PolynomialLabel (fun x y => spinEval (f x y) (a x y)) :=
  ((k 0).smul (h 0)).add ((k 1).smul (h 1))

variable (T : TensorLaw P D) (i : Bool)
theorem charge_label (A : HookFrame V) {c : ℂ → ℂ → ℂ} (hc : OnLines c)
    (u : WeylPair) (v : V) :
    PolynomialLabel (fun x y => A.q (elementary i (c x y) u) (continued T i x y v)) := by
  simp only [HookFrame.q,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
  have h := (continued_ext T i v).1
  exact ((h.apply (A.bar 0)).smul (elementary_lines i u 0 hc)).add
    ((h.apply (A.bar 1)).smul (elementary_lines i u 1 hc))

theorem continued_left (u : WeylPair) (v : V) (x y : ℂ) :
    continued T i x y (F.leftHook.q u v) =
      F.leftHook.q (elementary i x u) (continued T i x y v) := by
  apply (continued_ext T i _).1.identify (charge_label T i F.leftHook first_lines u v) _ x y
  intro z
  obtain ⟨g,e⟩ := B.full _ (elementary_det i z)
  rw [continued_real T i e,continued_real T i e,R.left,e]

theorem continued_right (u : WeylPair) (v : V) (x y : ℂ) :
    continued T i x y (F.rightHook.q u v) =
      F.rightHook.q (elementary i y u) (continued T i x y v) := by
  apply (continued_ext T i _).1.identify (charge_label T i F.rightHook last_lines u v) _ x y
  intro z
  obtain ⟨g,e⟩ := B.full _ (elementary_det i z)
  rw [continued_real T i e,continued_real T i e,R.right,e,elementary_star]

theorem continued_current (u d : WeylPair) (x y : ℂ) :
    continued T i x y (F.axialState (u,d)) =
      F.axialState (elementary i x u,elementary i y d) := by
  have h : PolynomialLabel (fun x y => F.axialState (elementary i x u,elementary i y d)) := by
    simp only [PointMultiplet.axial_eval]
    apply polar_eval (f:=fun x _ => elementary i x u)
      (a:=fun _ y j => F.rightHook.j j (elementary i y d))
      (fun j => elementary_lines i u j first_lines)
    intro j
    exact (finite_label (a:=fun _ y => elementary i y d)
      (fun k => elementary_lines i d k last_lines)).apply (spinColumn (F.rightHook.J j))
  apply (continued_ext T i _).1.identify h _ x y
  intro z
  obtain ⟨g,e⟩ := B.full _ (elementary_det i z)
  rw [continued_real T i e,R.axial,e,elementary_star]

theorem continued_tensor (Y : SpecialTensor R) (d : WeylPair) (x y : ℂ) :
    continued T i x y (Y.table (dottedMonomial 4 d)) =
      Y.table (dottedMonomial 4 (elementary i y d)) := by
  have h := (paired_label i 0 4 (spinUnit 0) d).apply Y.table
  simp only [spinPair_dotted] at h
  apply (continued_ext T i _).1.identify h _ x y
  intro z
  obtain ⟨g,e⟩ := B.full _ (elementary_det i z)
  rw [continued_real T i e,Y.rotate,e,elementary_star]

#print axioms XuGap.SelectedSector.polar_eval
#print axioms XuGap.SelectedSector.charge_label
#print axioms XuGap.SelectedSector.continued_left
#print axioms XuGap.SelectedSector.continued_right
#print axioms XuGap.SelectedSector.continued_current
#print axioms XuGap.SelectedSector.continued_tensor
end XuGap.SelectedSector
