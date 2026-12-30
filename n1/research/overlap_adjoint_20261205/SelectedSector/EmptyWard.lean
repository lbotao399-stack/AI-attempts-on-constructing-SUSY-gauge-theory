import SelectedSector.Punctured
import XuGap.ScalarVariation

/-! The vacuum has no exterior charge insertion. At separated sites,
the mixed anticommutator gives both zero derivatives, including the
Euclidean time direction with its original phase. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R}
attribute [local instance] sphere_compact
variable {I : Type} {p : Separated I V} {L : SiteData I V}

def EmptyWard (P : PointParity R) (L : SiteData I V) (i : I) : Prop :=
  ∀ x, separatedAt (L.radius i) x → ∀ j v w,
    L.obs i x (F.bar j v) w + L.obs i x (P.sign v) (F.bar j w) = 0

variable {i : I} {s u : V} (e : EmptyWard P L i) (a : ScalarSource C s u)

omit [MeasurableSpace Λ] in
theorem chiral_vector (m : V →ₗ[ℂ] ℂ) (h : ∀ k j, m (F.bar j (F.Q k s)) = 0)
    (hs : ∀ j, F.bar j s = 0) (v : Momentum) : m (F.vectorEnd v s) = 0 := by
  have z (k j) : m (F.deriv k j s) = 0 := by
    have d := congrArg m (F.mixed k j s)
    rw [map_add,h,hs,map_zero,map_zero,add_zero,map_smul,smul_eq_mul] at d
    exact (mul_eq_zero.mp d.symm).resolve_left two_ne_zero
  simp only [PointMultiplet.vectorEnd_apply,PointMultiplet.vector,map_sum,map_smul,
    pauliRead_map,z,pauliRead_zero,smul_zero,Finset.sum_const_zero]

include a e in
theorem EmptyWard.vector (x) (hx : separatedAt (L.radius i) x) (v : Momentum) :
    L.obs i x (F.vectorEnd v s) s = 0 ∧ L.obs i x s (F.vectorEnd v s) = 0 := by
  constructor
  · refine chiral_vector ((L.obs i x).flip s) ?_ a.closed v
    intro k j
    simpa only [a.closed,map_zero,add_zero] using e x hx j (F.Q k s) s
  · refine chiral_vector (L.obs i x s) ?_ a.closed v
    intro k j
    simpa only [a.closed,P.project_label a.scalar.1,map_zero,LinearMap.zero_apply,
      zero_add] using e x hx j s (F.Q k s)

include a e in
theorem EmptyWard.zero (pos : L.positionLaw (fun j => F.vectorEnd (euclidAxis j)))
    (x) (hx : separatedAt (L.radius i) x) :
    HasFDerivAt (fun y => L.obs i y s s) (0 : SitePair →L[ℝ] ℂ) x := by
  let d := fderiv ℝ (fun y => L.obs i y s s) x
  have h (j) : d (euclidAxis j,0) = 0 ∧ d (0,euclidAxis j) = 0 := by
    have f := e.vector a x hx (euclidAxis j)
    simpa only [d,f.1,f.2,mul_zero] using pos i x hx s s j
  have z : d = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,w⟩
    have g : (v,w) = (∑ j, v j • ((euclidAxis j,0) : SitePair)) +
        ∑ j, w j • ((0,euclidAxis j) : SitePair) := by
      apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,euclid_sum_axes]
    rw [g,map_add,map_sum,map_sum]
    simp only [map_smul,fun j => (h j).1,fun j => (h j).2,smul_zero,Finset.sum_const_zero,
      add_zero,ContinuousLinearMap.zero_apply]
  rw [←z]
  exact (L.smooth i x hx s s).hasFDerivAt

include a e in
theorem EmptyWard.constant (pos : L.positionLaw (fun j => F.vectorEnd (euclidAxis j)))
    {x y : Momentum} (hx : x ≠ 0) (hx' : ‖x‖ < L.radius i)
    (hy : y ≠ 0) (hy' : ‖y‖ < L.radius i) :
    L.obs i (diagonal x) s s = L.obs i (diagonal y) s s := by
  refine punctured (L.pos i) (fun z => L.obs i (diagonal z) s s) ?_ hx hx' hy hy'
  intro z hn hz
  let d := (ContinuousLinearMap.id ℝ Momentum).prod (-(ContinuousLinearMap.id ℝ Momentum))
  have hd := (e.zero a pos _ (diagonal_small hn hz)).comp z d.hasFDerivAt
  simpa only [ContinuousLinearMap.zero_comp] using hd

#print axioms XuGap.SelectedSector.EmptyWard
#print axioms XuGap.SelectedSector.chiral_vector
#print axioms XuGap.SelectedSector.EmptyWard.vector
#print axioms XuGap.SelectedSector.EmptyWard.zero
#print axioms XuGap.SelectedSector.EmptyWard.constant
end XuGap.SelectedSector
