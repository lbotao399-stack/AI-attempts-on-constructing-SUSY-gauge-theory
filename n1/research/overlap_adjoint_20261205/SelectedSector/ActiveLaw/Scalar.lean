import ActiveLaw.Results

/-! Count the exact physical live and frozen masks at the selection radius. Keep the supplied reference matrix inside the logarithm. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}
open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open WindowLog (energy mean linear Inactive)
variable {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)
    {O : ActualPhysicalWindowResidual851.NativeWindowRoster G}
open ActualPhysicalWindowResidual851
open WindowLog (quadratic_sum row_ratio)
variable {w : G → ℝ}
open PhysicalWindows (Coordinate roster activeSet liveLinks frozen)
open WindowLog (Expansion blockTrace)
open ActualFiniteSU2OverlapU01
variable {l m : ℕ} [NeZero l] [NeZero m] {r r₀ ρ μ M : ℝ}
    {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)} {tree : Finset (Link (l*m))}
    {V : Windows I (Coordinate (l*m))} {U : Rows (Coordinate (l*m)) R}
    {hr : 0 ≤ r}

def Scalar (V : Windows I (Coordinate (l*m))) (U : Rows (Coordinate (l*m)) R)
    (O : NativeWindowRoster (Coordinate (l*m)))
    (seeds : Finset (ActualNativeFaceSelectorBall851.Site m)) (tree : Finset (Link (l*m)))
    (r₀ : ℝ) (D : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ) : Prop :=
  let A := fullSelectedGram V U
  let C := actualSymCovariance A O
  let live := liveLinks l m (AxialCopies.center l) seeds tree r₀
  let fixed := frozen l m (AxialCopies.center l) seeds tree r₀
  ∀ g J, 0 < g → 0 < J →
    Real.log ((Real.sqrt (2*Real.pi*g^2)^V.active.card * Real.sqrt C.det * J^live.card) /
      (scale g J^(Finset.univ \ tree).card / Real.sqrt D.det)) =
      -(fixed.card:ℝ)*Real.log (scale g J) - (Real.log A.det - Real.log D.det)/2 +
        (∑ x, ∑' k : ℕ, (-1:ℝ)^k / ((k:ℝ)+1) * blockTrace ((A*C-1)^(k+1)) x)/2

theorem scalar (e : Expansion V U ρ μ M hr)
    (mask : V.active = activeSet (liveLinks l m (AxialCopies.center l) seeds tree r₀))
    {D : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ} (d : D.PosDef) :
    Scalar V U (roster l m r hr) seeds tree r₀ D := by
  obtain ⟨p,c,_,a,b,_⟩ := e
  have s := (a.trans b).trans_lt (show (1:ℝ)/2 < 1 by norm_num)
  have i := count l m (AxialCopies.center l) seeds tree r₀
  intro g J hg hj
  rw [mask,i.1,i.2]
  exact extraction p c d s hg hj

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.Scalar
#print axioms XuGap.ActiveLaw.scalar
