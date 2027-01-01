import TargetFree.Smear
import TargetLabelMotion.Measured

/-! Connected separated pairs are linear probes on the original profile quotient.
They annihilate scalar shifts of a column. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {R : Type} [AddCommGroup R] {f g : Test}

def connected (W : Word R → ℂ) (f g : Test) (u v : R) : ℂ :=
  W [(u,f),(v,g)] - W [(u,f)] * W [(v,g)]

def lastSlot (h : Separated f g) (u : R) : Slot R where
  left := [(u,f)]
  f := g
  right := []
  ok := by
    have d : Disjoint (tsupport f) (tsupport g) :=
      Set.disjoint_left.mpr fun x x1 x2 => lt_irrefl _ (h.2.2 x x1 x x2)
    simp [Disjoined,d,h.1,h.2.1]

def loneSlot (R : Type) [Zero R] (h : Separated f g) : Slot R where
  left := []
  f := g
  right := []
  ok := by simp [Disjoined,h.2.1]

def row (W : Word R → ℂ) (h : Separated f g) (u : R) : profiles W →ₗ[ℂ] ℂ where
  toFun v := v.val (lastSlot h u) - W [(u,f)] * v.val (loneSlot R h)
  map_add' a b := by simp; ring
  map_smul' z a := by simp; ring

theorem row_eq (W : Word R → ℂ) (h : Separated f g) (u v : R) (a : profiles W)
    (e : ∀ t : Slot R, a.val t = W (t.fill v)) :
    row W h u a = connected W f g u v := by
  change a.val _ - _ * a.val _ = _
  rw [e,e]
  rfl

theorem scalar_killed (W : Word R → ℂ) (h : Separated f g) (u : R) (a : profiles W)
    (e : a.val (lastSlot h u) = W [(u,f)] * a.val (loneSlot R h)) :
    row W h u a = 0 := sub_eq_zero.mpr e

def pairing (W : Word R → ℂ) (h : Separated f g) (u : Labels → R) :
    profiles W →ₗ[ℂ] (Labels → ℂ) :=
  LinearMap.pi fun i => row W h (u i)

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

theorem pairing_eq (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (h : Separated f g) (u : Labels → X.R) (v : X.R) (i : Labels) :
    pairing W h u (projection hc hp hS hW v) i = connected W f g (u i) v := rfl

end
end TargetFree

#print axioms TargetFree.connected
#print axioms TargetFree.lastSlot
#print axioms TargetFree.loneSlot
#print axioms TargetFree.row
#print axioms TargetFree.row_eq
#print axioms TargetFree.scalar_killed
#print axioms TargetFree.pairing
#print axioms TargetFree.pairing_eq
