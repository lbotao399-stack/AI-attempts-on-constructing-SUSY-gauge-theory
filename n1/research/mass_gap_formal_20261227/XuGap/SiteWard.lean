import XuGap.SiteData
import XuGap.ProbeWard

/-!
# Move an odd charge to the spectator at separated points
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap


attribute [local instance] sphere_compact
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {Q : Fin 4 → Module.End ℂ V} {δ t : ℝ}
variable (A₀ : SiteData I V)

structure SiteWard (P₀ : Separated I V) (A₀ : SiteData I V) (q p : Module.End ℂ V) where
  move : I → I
  one : ∀ i v, P₀.eval i (q v) = P₀.eval (move i) v
  two : ∀ i x, separatedAt (A₀.radius i) x → separatedAt (A₀.radius (move i)) x →
    ∀ v w, A₀.obs (move i) x v w = A₀.obs i x (q v) w + A₀.obs i x (p v) (q w)

variable {A₀} {q p : Module.End ℂ V} (A : SiteWard P₀ A₀ q p)

theorem SiteWard.small (i : I) :
    ∀ᶠ t in atTop, ∀ v w, A₀.angular (A.move i) t v w =
      A₀.angular i t (q v) w + A₀.angular i t (p v) (q w) := by
  filter_upwards [eventually_radial (A₀.pos i),eventually_radial (A₀.pos (A.move i))] with t h e
  intro v w
  apply ContinuousMap.ext
  intro ω
  rw [ContinuousMap.add_apply,A₀.angular_apply _ e,A₀.angular_apply _ h,A₀.angular_apply _ h]
  exact A.two i _ (relativeSite_small h ω) (relativeSite_small e ω) v w

def SiteWard.transfer : ProbeTransfer P₀ A₀.angular q p := ⟨A.move,A.one,A.small⟩

#print axioms XuGap.SiteWard.small

end XuGap
