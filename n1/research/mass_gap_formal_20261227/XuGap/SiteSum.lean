import XuGap.SiteData
import XuGap.ProbeSum

/-!
# Finite spectator sums remain separated on the common smaller ball
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap


attribute [local instance] sphere_compact
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {Q : Fin 4 → Module.End ℂ V} {δ t : ℝ}
variable (A₀ : SiteData I V)

structure SiteSum (P₀ : Separated I V) (A₀ : SiteData I V) where
  mix : ℂ → ℂ → I → I → I
  one : ∀ a b i k v, P₀.eval (mix a b i k) v = a • P₀.eval i v + b • P₀.eval k v
  two : ∀ a b i k x, separatedAt (A₀.radius i) x → separatedAt (A₀.radius k) x →
    separatedAt (A₀.radius (mix a b i k)) x → ∀ v w,
    A₀.obs (mix a b i k) x v w = a • A₀.obs i x v w + b • A₀.obs k x v w

variable {A₀} (N : SiteSum P₀ A₀)

theorem SiteSum.small (a b : ℂ) (i k : I) :
    ∀ᶠ t in atTop, ∀ v w, A₀.angular (N.mix a b i k) t v w =
      a • A₀.angular i t v w + b • A₀.angular k t v w := by
  filter_upwards [eventually_radial (A₀.pos i),eventually_radial (A₀.pos k),
    eventually_radial (A₀.pos (N.mix a b i k))] with t h j e
  intro v w
  apply ContinuousMap.ext
  intro ω
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
    A₀.angular_apply _ e,A₀.angular_apply _ h,A₀.angular_apply _ j]
  exact N.two a b i k _ (relativeSite_small h ω) (relativeSite_small j ω)
    (relativeSite_small e ω) v w

def SiteSum.probes : ProbeSum P₀ A₀.angular := ⟨N.mix,N.one,N.small⟩

#print axioms XuGap.SiteSum.small

end XuGap
