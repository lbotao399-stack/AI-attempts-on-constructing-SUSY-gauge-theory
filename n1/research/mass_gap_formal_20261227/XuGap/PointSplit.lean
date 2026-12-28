import XuGap.SpectralWeight

/-!
# The two parity projections and the dotted charge
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable (P : PointParity R)
variable (h : R.Weights)

def PointParity.positive : Module.End ℂ V := (1/2:ℂ) • (LinearMap.id + P.sign)

def PointParity.negative : Module.End ℂ V := (1/2:ℂ) • (LinearMap.id - P.sign)

theorem PointParity.project_even (e : P.sign s = s) : P.positive s = s := by
  simp only [PointParity.positive,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,e]
  module

theorem PointParity.project_odd (s : V) : P.sign (P.negative s) = -P.negative s := by
  simp only [PointParity.negative,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_smul,map_sub,P.invol]
  module

theorem PointParity.switch (d : WeylPair) (s : V) :
    F.rightHook.q d (P.negative s) = P.positive (F.rightHook.q d s) := by
  simp only [PointParity.positive,PointParity.negative,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_sub,P.polar]
  module

theorem PointParity.project_label (e : SingleParity F false s) : P.sign s = s := by
  apply F.detects
  intro t p
  have k : F.smear t true s = 0 := e t
  cases p <;> simp [P.test,k]

theorem PointParity.odd_commute (L : Module.End ℂ V) (k : ∀ s, P.sign (L s) = L (P.sign s))
    (v : V) : L (P.negative v) = P.negative (L v) := by
  simp only [PointParity.negative,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_smul,map_sub,k]

#print axioms XuGap.PointParity.project_even
#print axioms XuGap.PointParity.project_odd
#print axioms XuGap.PointParity.switch
#print axioms XuGap.PointParity.project_label
#print axioms XuGap.PointParity.odd_commute

end XuGap
