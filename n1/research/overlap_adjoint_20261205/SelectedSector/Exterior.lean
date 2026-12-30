import SelectedSector.UnitSite

/-! Only the two-site graded Ward law is required on the original
spectator generators. Both laws on all finite sums follow with the
original spectator-first sign. -/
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
open NativeOriginalFreeSpectator947
variable {u : V}

structure Exterior (P : PointParity R) (L : SiteData I V) (u : V) where
  pos : L.positionLaw (fun j => F.vectorEnd (euclidAxis j))
  detects : ∀ v w, (∀ i, atUnit L u i v = atUnit L u i w) → v = w
  move : Bool → Fin 2 → I → ProbeIndex I
  pair : ∀ b j i x, separatedAt (L.radius i) x → ∀ v w,
    Finsupp.linearCombination ℂ (fun k => L.obs k x) (move b j i) v w =
      L.obs i x (originalCharge (F:=F) b j v) w +
        L.obs i x (P.sign v) (originalCharge (F:=F) b j w)

def family (L : SiteData I V) : SiteData (ProbeIndex I) V :=
  freeProbeSiteData L.radius L.pos L.obs L.smooth

variable (e : Exterior P L u) (a : ScalarIdentity F u)

def Exterior.tests : Separated (ProbeIndex I) V := freeProbeEval (atUnit L u) e.detects

omit [MeasurableSpace Λ] in
theorem unit_charge (a : ScalarIdentity F u) (b : Bool) (j : Fin 2) :
    originalCharge (F:=F) b j u = 0 := by
  cases b
  · change F.Q j u = 0
    apply F.detects
    intro t p
    obtain ⟨c,h⟩ := a.trivial t
    have k : F.smear t true u = 0 := a.even t
    cases p <;> simp [F.hQ,h,k,Superalgebra.undotted,rotatedAction_one]
  · exact a.closed j

include e a in
theorem Exterior.single (b : Bool) (j : Fin 2) (i : I) (v : V) :
    atUnit L u i (originalCharge (F:=F) b j v) =
      Finsupp.linearCombination ℂ (atUnit L u) (e.move b j i) v := by
  let m := e.move b j i
  let r := min (L.radius i) (probeRadius L.radius m)
  have hr : 0 < r := lt_min (L.pos i) (probeRadius_pos L.radius L.pos m)
  have hs : ‖side r‖ < r := (side_norm hr).trans_lt (half_lt_self hr)
  have h₁ := hs.trans_le (min_le_left _ _)
  have h₂ := hs.trans_le (min_le_right _ _)
  have d := e.pair b j i _ (side_valid (side_ne hr) h₁) v u
  rw [unit_charge a,map_zero,add_zero] at d
  rw [atUnit_read a e.pos i _ (side_ne hr) h₁,←d]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [atUnit_read a e.pos k _ (side_ne hr) (h₂.trans_le (probeRadius_le L.radius m k hk))]

def Exterior.separated (a : ScalarIdentity F u) : SeparatedTests P e.tests (family L) :=
  nativeOriginalSeparatedTests P L.radius L.pos (atUnit L u) L.obs e.detects L.smooth
    e.move (e.single a) e.pair e.pos

#print axioms XuGap.SelectedSector.Exterior
#print axioms XuGap.SelectedSector.family
#print axioms XuGap.SelectedSector.Exterior.tests
#print axioms XuGap.SelectedSector.unit_charge
#print axioms XuGap.SelectedSector.Exterior.single
#print axioms XuGap.SelectedSector.Exterior.separated
end XuGap.SelectedSector
