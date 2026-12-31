import TargetShortDistance.Odd
import TargetShortDistance.Recover
import TargetShortDistance.Cross
import TargetShortDistance.Balance
import TargetShortDistance.Gram

/-! Literal normalized charged words and the crossed reflected tests. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales}

def pair (v u : V) (f g : Test) : Word V := [(v,f),(u,g)]

def full (j : (Field → ℂ) →ₗ[ℂ] V) (s : Scales) (n : ℕ) (f g : Test) : Word V :=
  pair (((logFactor s n ^ 2 : ℝ) : ℂ) • j (unit (.bilinear false))) (j (unit (.bilinear true))) f g

def raw2 (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (a : Running s) (n : ℕ) (f g : Test) : Array2 := fun r =>
  value G (pair (normalized a j n false r.1) (normalized a j n true r.2) f g)

def echoTests (d : ℝ) (f g : Test) : Fin 4 → Test :=
  ![imageTest d g,imageTest d f,f,g]

def raw4 (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (a : Running s) (n : ℕ) (d : ℝ) (f g : Test) : Array4 := fun r t =>
  value G (word (cross o (normalized a j n false) (normalized a j n true) r t)
    (echoTests d f g))

theorem echo_pair (o : Ops V) (d : ℝ) (x y : V) (f g : Test) :
    twice o d (pair x y f g) = word ![o.star y,o.star x,x,y] (echoTests d f g) := rfl

theorem echo_order {R d : ℝ} {w : Word V} (hw : Slab R w) (h : 2 * R < d) :
    Decreasing (twice o d w) := by
  obtain ⟨_,_,_,_,_,_,e⟩ := hw.double o h
  exact e

def physical (j : (Field → ℂ) →ₗ[ℂ] V) (s : Scales) (p n : ℕ) : Word V :=
  full j s n (pack s n (hi p)) (pack s n (lo p))

theorem physical_slab (j : (Field → ℂ) →ₗ[ℂ] V) (s : Scales) (p n : ℕ) :
    Slab (2 * s.r n) (physical j s p n) :=
  slab_two (pack_sep s n (pair_sep p)) ((hi_bound p).pack s n) ((lo_bound p).pack s n) _ _

end
end TargetReconstruction.ShortTest
