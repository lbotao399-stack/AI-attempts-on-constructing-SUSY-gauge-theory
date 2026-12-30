import SelectedSector.Separating
import SelectedSector.Rotations

/-! From separated A profiles, the periodic complementary shell and
the two empty-word remainders. Periodic rotation symmetry is not used. -/
noncomputable section
open Set Filter Topology
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}

/-- All field coefficients belong to the A quotient. The periodic
measurement m is applied to those same coefficients. -/
structure Periodic (A : Rotations b q neutral G) (ξ ξP : ℂ) where
  m : E →ₗ[ℂ] ℂ
  test : Tests E (atTop : Filter ℕ)
  shell : Y → ℕ → E
  current : Y → ℕ → Fin test.count → ℂ
  expansion : ∀ y j, Tendsto (fun n => current y n j - test.row n (shell y n) j) atTop (𝓝 0)
  original : ∀ y j, Tendsto (fun n => current y n j - test.row n (b y) j) atTop (𝓝 0)
  complement : ∀ y, Tendsto (fun n => m (shell y n)) atTop (𝓝 0)
  d : ℕ → E
  u : G → ℕ → E
  pair : G → ℕ → Fin test.count → ℂ
  rotated : ∀ g j, Tendsto (fun n => pair g n j - test.row n (u g n) j) atTop (𝓝 0)
  covariance : ∀ g j, Tendsto (fun n => pair g n j - test.row n (A.act g (d n)) j)
    atTop (𝓝 0)
  exterior : Tests V (atTop : Filter ℕ)
  ward : ∀ g j, Tendsto (fun n => exterior.row n (q (A.act g (d n))) j) atTop (𝓝 0)
  number : G → ℕ → ℂ
  regular : ∀ g, Tendsto (fun n => number g n - ξ) atTop (𝓝 0)
  empty : ∀ g, Tendsto (fun n => ξP - number g n - m (u g n)) atTop (𝓝 0)

variable {ξ ξP : ℂ} (P : Periodic A ξ ξP)

omit [FiniteDimensional ℂ V] in
theorem Periodic.kill (y : Y) : P.m (b y) = 0 := by
  have h := P.test.compare (P.shell y) (fun _ => b y) (P.current y)
    (P.expansion y) (P.original y)
  have ht : Tendsto (P.shell y) atTop (𝓝 (b y)) := by
    simpa only [sub_add_cancel,zero_add] using h.add_const (b y)
  exact tendsto_nhds_unique ((P.m.continuous_of_finiteDimensional.tendsto _).comp ht)
    (P.complement y)

omit [FiniteDimensional ℂ V] in
theorem Periodic.rotate (g : G) :
    Tendsto (fun n => P.u g n - A.act g (P.d n)) atTop (𝓝 0) :=
  P.test.compare (P.u g) (fun n => A.act g (P.d n)) (P.pair g)
    (P.rotated g) (P.covariance g)

omit [FiniteDimensional ℂ E] in
theorem Periodic.closed (g : G) :
    Tendsto (fun n => q (A.act g (P.d n))) atTop (𝓝 0) :=
  P.exterior.zero _ (P.ward g)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Periodic.constant (g : G) :
    Tendsto (fun n => ξP - ξ - P.m (P.u g n)) atTop (𝓝 0) := by
  have h := (P.empty g).add (P.regular g)
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by ring)

include P in
theorem Periodic.same : ξP = ξ :=
  NativeWardScalar947.actual_rotated_scalar_equal A.act A.weight A.total neutral b q P.m
    ξ ξP P.d P.u A.averaged A.shell.scalar_exact P.kill P.rotate P.closed P.constant

#print axioms XuGap.SelectedSector.Periodic
#print axioms XuGap.SelectedSector.Periodic.kill
#print axioms XuGap.SelectedSector.Periodic.rotate
#print axioms XuGap.SelectedSector.Periodic.closed
#print axioms XuGap.SelectedSector.Periodic.constant
#print axioms XuGap.SelectedSector.Periodic.same
end XuGap.SelectedSector
