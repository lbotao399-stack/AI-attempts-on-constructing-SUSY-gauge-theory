import XuGap.CurrentWard

/-!
# Concrete input family with no regularity argument

Trace factors need not be gauge invariant individually. Closure
tests use the original paths, clovers and full physical equation.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01

inductive WardScalar (n : ℕ) where
  | scalar (c : ℂ)
  | path (x : Site n) (s : List Step) (i j : Fin 2)
  | loop (x : Site n) (s : List Step)
  | curvature (x : Site n) (i j : Fin 4) (c : Fin 3)
  | add (f g : WardScalar n)
  | mul (f g : WardScalar n)
  | conj (f : WardScalar n)

variable {n : ℕ} [NeZero n]

def WardScalar.value (V : Config n) : WardScalar n → ℂ
  | .scalar c => c
  | .path x s i j => holonomy V x s i j
  | .loop x s => trace (holonomy V x s)
  | .curvature x i j c => (curvatureCoord V x i j c : ℂ)
  | .add f g => value V f + value V g
  | .mul f g => value V f * value V g
  | .conj f => star (value V f)

theorem WardScalar.regular (l : Link n) (a : Fin 3) (f : WardScalar n) :
    LinkC1 l a (fun V => f.value V) := by
  intro p h
  induction f with
  | scalar c => exact pathC1_const c
  | path x s i j => exact ((oneLink_regular l a).pathTest x s).entry i j
  | loop x s => exact ((oneLink_regular l a).pathTest x s).tr
  | curvature x i j c => exact ((oneLink_regular l a).curvature x i j c).complex
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg
  | conj f hf => exact hf.star

inductive WardRow (r : ActualU1FiniteRegulator) where
  | field (v : r.slots → ℂ)
  | bare (v : r.slots → ℂ)
  | clover (c : CloverLabel r.geometry.n)
  | equation (v : r.slots → ℂ)
  | add (u v : WardRow r)
  | scale (f : WardScalar r.geometry.n) (u : WardRow r)

variable {r : ActualU1FiniteRegulator}

def WardRow.value (V : r.gaugeConfig) : WardRow r → r.slots → ℂ
  | .field v => r.physicalFieldRow v
  | .bare v => v
  | .clover c => cloverTest r V c
  | .equation v => r.physicalEquationRow V v
  | .add u v => fun j => value V u j + value V v j
  | .scale f u => fun j => f.value V * value V u j

theorem WardRow.regular (l : Link r.geometry.n) (a : Fin 3) (u : WardRow r) :
    LinkRow r l a (fun V => u.value V) := by
  induction u with
  | field v => exact linkRow_fixed _ _ _ (r.physicalFieldRow v)
  | bare v => exact linkRow_fixed _ _ _ v
  | clover c => exact linkRow_clover _ _ _ c
  | equation v => exact linkRow_equation _ _ _ v
  | add u v hu hv => exact fun j p h => (hu j p h).add (hv j p h)
  | scale f u hu => exact fun j => (f.regular l a).mul (hu j)

variable {k : ℕ} (f : WardScalar r.geometry.n) (u : WardRow r) (B : Fin k → WardRow r)

def wardRowsAt (B : Fin k → WardRow r) (V : r.gaugeConfig) : Matrix (Fin k) r.slots ℂ :=
  Matrix.of fun i => (B i).value V

theorem WardRow.all_regular : WardRegular r
    (fun V => f.value V) (fun V => u.value V) (wardRowsAt B) :=
  fun l a => ⟨f.regular l a,u.regular l a,fun i => (B i).regular l a⟩

theorem original_physical_Ward (ξ : Site r.geometry.n → Fin 4 → ℂ) (g : ℝ) :
    currentWardStatement r ξ g (fun V => f.value V) (fun V => u.value V) (wardRowsAt B) :=
  original_current_Ward ξ g (WardRow.all_regular f u B)

end XuGap

#print axioms XuGap.WardScalar.regular
#print axioms XuGap.WardRow.regular
#print axioms XuGap.WardRow.all_regular
#print axioms XuGap.original_physical_Ward
