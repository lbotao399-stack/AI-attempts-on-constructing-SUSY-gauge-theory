import ActiveLaw.Factor

/-! The measure, its strictly positive normalizers, and the equality for insertions use one active space and the identical fixed-sector affine rows. -/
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

def Integrated (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) : Prop :=
  let A := fullSelectedGram W Y
  let C := actualSymCovariance A O
  let w := mean A O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active C)⁻¹
  (inherited W.active O).cov Y = active W.active C ∧
    (inherited W.active O).mean Y = (fun i : W.active => w i) ∧
    ∀ g, 0 < g → Law W Y C w g ∧
      Integrable (fun x => Real.exp (-squares W Y x / g^2)) ∧
      (0 < ∫ x, Real.exp (-squares W Y x / g^2)) ∧
      ((∫ x, Real.exp (-squares W Y x / g^2)) =
        Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt A⁻¹.det *
          Real.exp (-energy W Y (minimizer W Y)/g^2)) ∧
      Integrable (fun z => Real.exp (exponent W Y C w g z)) ν ∧
      (0 < ∫ z, Real.exp (exponent W Y C w g z) ∂ν) ∧
      ((∫ z, Real.exp (exponent W Y C w g z) ∂ν) = Real.sqrt A⁻¹.det / Real.sqrt C.det *
        Real.exp (-energy W Y (minimizer W Y)/g^2)) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (f : (W.active → ℝ) → F), StronglyMeasurable f →
        (Integrable (fun x => Real.exp (-squares W Y x / g^2) • f x) ↔
          Integrable (fun z => Real.exp (exponent W Y C w g z) • f (translate W w g z)) ν) ∧
        (Integrable (fun x => Real.exp (-squares W Y x / g^2) • f x) →
          (∫ x, Real.exp (-squares W Y x / g^2) • f x) =
            (Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det) •
              (∫ z, Real.exp (exponent W Y C w g z) • f (translate W w g z) ∂ν) ∧
          (∫ x, Real.exp (-squares W Y x / g^2))⁻¹ •
            (∫ x, Real.exp (-squares W Y x / g^2) • f x) =
              (∫ z, Real.exp (exponent W Y C w g z) ∂ν)⁻¹ •
                (∫ z, Real.exp (exponent W Y C w g z) • f (translate W w g z) ∂ν))

theorem integrated (e : Expansion V U ρ μ M hr) :
    Integrated V U (roster l m r hr) := by
  obtain ⟨p,c,_,a,b,_⟩ := e
  have s := (a.trans b).trans_lt (show (1:ℝ)/2 < 1 by norm_num)
  have i := common_column V U (roster l m r hr)
  refine ⟨i.1,i.2,fun g hg => ?_⟩
  have h := from_rows V U (O := roster l m r hr) p c s rfl hg
  have v := exact_integral V U p hg
  have q := exact_expectation V U p c hg h
  refine ⟨h,v.1,lower V U p hg,v.2,q.1,expectation_pos V U p c hg h,q.2,?_⟩
  intro F _ _ _ f hf
  exact ⟨integrable V U hf h c hg,fun t =>
    ⟨(observable V U hf h c hg t).2,normalized V U p c hg h hf t⟩⟩

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.Integrated
#print axioms XuGap.ActiveLaw.integrated
