import XuGap.SeparatedRadius

/-!
# Local two-point functions tested against separated spectators

Each spectator comes with a positive distance to the two moving
insertions. No value or derivative on a collision diagonal is used.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap


attribute [local instance] sphere_compact
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {Q : Fin 4 → Module.End ℂ V} {δ t : ℝ}

structure SiteData (I V : Type) [AddCommGroup V] [Module ℂ V] where
  radius : I → ℝ
  pos : ∀ i, 0 < radius i
  obs : I → SitePair → PairValue V
  smooth : ∀ i x, separatedAt (radius i) x → ∀ v w,
    DifferentiableAt ℝ (fun y => obs i y v w) x

variable (A₀ : SiteData I V)

theorem SiteData.continuous_shell (i : I) (h : Real.exp (-t)/2 < A₀.radius i)
    (v w : V) :
    Continuous fun ω : UnitSphere₃ => A₀.obs i (relativeSite t ω.val) v w := by
  apply continuous_iff_continuousAt.mpr
  intro ω
  exact ((A₀.smooth i _ (relativeSite_small h ω) v w).continuousAt.comp
    (relativeSite t).continuous.continuousAt).comp continuous_subtype_val.continuousAt

def SiteData.shell (i : I) (h : Real.exp (-t)/2 < A₀.radius i) : SpherePair V where
  toFun v :=
    { toFun w := ⟨_,A₀.continuous_shell i h v w⟩
      map_add' a b := by ext ω; simp
      map_smul' c a := by ext ω; simp }
  map_add' v w := by ext a ω; simp
  map_smul' c v := by ext a ω; simp

def SiteData.angular (i : I) (t : ℝ) : SpherePair V :=
  if h : Real.exp (-t)/2 < A₀.radius i then A₀.shell i h else 0

theorem SiteData.angular_apply (i : I) (h : Real.exp (-t)/2 < A₀.radius i)
    (v w : V) (ω : UnitSphere₃) :
    A₀.angular i t v w ω = A₀.obs i (relativeSite t ω.val) v w := by
  rw [angular,dif_pos h]
  rfl

#print axioms XuGap.SiteData.continuous_shell
#print axioms XuGap.SiteData.angular_apply

end XuGap
