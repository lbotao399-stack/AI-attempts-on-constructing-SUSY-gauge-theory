import SelectedSector.CommonSite

/-! Every sector has exactly the same exterior readings when
written in the original coordinates. This also proves the full
free spectator identity at every site, including its zero extension. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000

open NativeOriginalFreeSpectator947
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {P : Module.End ℂ W} {T : SiteData I W}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} (N : Laws J Z.fields)
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (O : Orbit J M B)
variable (u : CommonSite J P T) (hp : M.a M.z = P)

include hp in
theorem Orbit.sign_read (v : N.Space Z) :
    N.equiv Z ((O.parity N).sign v) = P (N.equiv Z v) := by
  rw [←hp]
  exact M.pushed N M.z v

include u hp in
def CommonSite.exterior : Exterior (O.parity N) (pullSite (N.equiv Z) T) (N.unit Z) where
  pos := by
    intro i x h v w j
    simp only [pullSite.obs,N.vector]
    exact u.pos i x h _ _ j
  detects v w h := by
    apply (N.equiv Z).injective
    apply u.detects
    intro i
    have z := h i
    rw [pullSite.unit,pullSite.unit,N.unit_read] at z
    exact z
  move := u.move
  pair := by
    intro b j i x hx v w
    rw [pullSite.word,pullSite.obs,pullSite.obs,N.charge,N.charge,O.sign_read N hp]
    exact u.pair b j i x hx _ _

theorem CommonSite.eval (j : ProbeIndex I) (v : N.Space Z) :
    (u.exterior N O hp).tests.eval j v = u.tests.eval j (N.equiv Z v) := by
  change Finsupp.linearCombination ℂ (atUnit (pullSite (N.equiv Z) T) (N.unit Z)) j v = _
  rw [pullSite.single,N.unit_read]
  rfl

#print axioms XuGap.SelectedSector.Orbit.sign_read
#print axioms XuGap.SelectedSector.CommonSite.exterior
#print axioms XuGap.SelectedSector.CommonSite.eval
end XuGap.SelectedSector
