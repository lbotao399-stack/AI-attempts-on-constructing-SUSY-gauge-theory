import SelectedSector.Stress
import XuGap.ActualStressNormalizationFromOriginal

/-! Express the normalized translation commutator using three actual
ordered words. There is no unbounded momentum insertion in the roster. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open NativeSchwartz
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

def Current.source (j : HookIdx) : Bool × W := (false,upperStress J.stress j 0)

def Current.wall (F : ContinuumFields S.resolution (Bool × W)) (j : HookIdx) (n : ℕ) :=
  F.hookOperator (J.source j) (fixedProfile ((n:ℝ)+1))

def Current.difference (F : ContinuumFields S.resolution (Bool × W)) (j : HookIdx) (n : ℕ) :=
  J.wall F j n - F.raisedP j

def Current.defect (F : ContinuumFields S.resolution (Bool × W)) (j : HookIdx) (n : ℕ)
    (i : Bool × W) (f : SpaceTest) :=
  probeWord (F.smear i f).act (J.difference F j n)

def upper (Q bar : Fin 2 → Module.End ℂ W) (j : HookIdx) (w : W) : W :=
  let y := pauliRead j (fun x => actualCommonClassDeriv Q bar x.1 x.2 w)
  if j = 0 then y else -y

def pushing {D : Submodule ℂ H} (A : Module.End ℂ D) :
    Module.End ℂ (Module.End ℂ D) :=
  Complex.I • (LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A)

variable (T : Tags F Q bar)

theorem Tags.component (j : HookIdx) (f : OriginalRealCompactTest) (p : Bool) (w : W) :
    T.R f p (pauliRead j (fun x => actualCommonClassDeriv Q bar x.1 x.2 w)) =
      pushing (T.R f p w) (F.susy.P j) := by
  conv_rhs => rw [← pauliRead_bispinor F.susy.P j]
  rw [pauliRead_map,pauliRead_map]
  exact congrArg (pauliRead j) (funext fun x =>
    (actualCommonClassDeriv_read F T.K T.R T.read T.parity Q bar T.hq T.hb f p x.1 x.2 w).symm)

theorem Tags.raised (j : HookIdx) (f : OriginalRealCompactTest) (p : Bool) (w : W) :
    T.R f p (upper Q bar j w) = probeWord (T.R f p w) (F.raisedP j) := by
  change _ = pushing (T.R f p w) (F.raisedP j)
  simp only [upper,ContinuumFields.raisedP]
  split
  · exact T.component _ _ _ _
  · rw [map_neg,map_neg,T.component]

include T in
theorem Tags.ordered (j : HookIdx) (n : ℕ) (p : Bool) (w : W)
    (f : OriginalRealCompactTest) :
    J.defect F j n (p,w) f.val =
      Complex.I • (J.wall F j n * (F.smear (p,w) f.val).act -
        (F.smear (p,w) f.val).act * J.wall F j n) -
        (F.smear (p,upper Q bar j w) f.val).act := by
  rw [Current.defect,Current.difference,map_sub,←T.read,←T.read,T.raised]
  rfl

theorem Current.wall_read (j : HookIdx) (n : ℕ) :
    J.wall F j n = (F.smear (J.source j)
      (realSpaceTest _ (fixedProfile_compact (by simp : 1 ≤ (n:ℝ)+1)))).act :=
  F.hook_compact _ _ _

theorem Current.back (j : HookIdx) (n : ℕ)
    (hp : CoreAdjoint (F.raisedP j) (F.raisedP j)) :
    ∃ U, CoreAdjoint (J.difference F j n) U := by
  rw [Current.difference,J.wall_read]
  exact ⟨_,(show CoreAdjoint _ _ from (F.smear _ _).formal).sub hp⟩

#print axioms XuGap.SelectedSector.Current.source
#print axioms XuGap.SelectedSector.Current.wall
#print axioms XuGap.SelectedSector.Current.difference
#print axioms XuGap.SelectedSector.Current.defect
#print axioms XuGap.SelectedSector.upper
#print axioms XuGap.SelectedSector.pushing
#print axioms XuGap.SelectedSector.Tags.component
#print axioms XuGap.SelectedSector.Tags.raised
#print axioms XuGap.SelectedSector.Tags.ordered
#print axioms XuGap.SelectedSector.Current.wall_read
#print axioms XuGap.SelectedSector.Current.back
end XuGap.SelectedSector
