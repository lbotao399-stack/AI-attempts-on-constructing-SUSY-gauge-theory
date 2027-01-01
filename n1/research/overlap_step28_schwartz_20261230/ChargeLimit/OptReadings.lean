import ChargeLimit.OptInvariant
import ChargeLimit.OptExchange

/-! Literal signs and fourth-order Maxwell estimate for the original, possibly discontinuous maximizing selection. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

variable (K : Force.Collar c)

open Tree (factor symmetricForce)

theorem feasible (k : Tangent U A) (hb : Large K β)
    (h : ∀ t, Maximizes β c (U t) (u t)) :
    Tree.Feasible U (rooted u) := by
  have he := maximizer K hb k h
  exact ⟨Tree.smooth_iff.mpr ⟨_,he,fun _ q => q.unique he⟩,
    fun t => (Forest.product _).trans (h t).1⟩

theorem ward (k : Tangent U A) (hb : Large K β)
    (h : ∀ t, Maximizes β c (U t) (u t)) (x : Lattice N) (i : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => Adapter.ward β (wilsonFamily N β K.valid) x i a (u t))
      (factor K β * symmetricForce (A a) i x) 0 := by
  have he := maximizer K hb k h
  refine (he.ward K (Forest.optimum_align A) hb.positive.ne' x i a).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => (ward_anchored (Forest.anchor (u t)) _ β x i a (u t)).symm

theorem literal (k : Tangent U A) (hb : Large K β)
    (h : ∀ t, Maximizes β c (U t) (u t)) (x : Lattice N) (i : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => Adapter.literal β (wilsonFamily N β K.valid) x i a (u t))
      (2 * (factor K β * symmetricForce (A a) i x)) 0 := by
  simp only [Adapter.coefficient]
  exact (ward K k hb h x i a).const_mul 2

theorem force_bound (k : Tangent U A) (hb : Large K β)
    (h : ∀ t, Maximizes β c (U t) (u t)) (a : Fin 3) :
    Whitney.edgeNorm (Tree.forceReading β K.valid u a - (2 * factor K β) • Tree.stencil (A a)) ≤
      1048640 * factor K β * Whitney.edgeNorm (Whitney.lapEdges (Whitney.lapEdges (A a))) := by
  have he : Tree.forceReading β K.valid u a = Tree.forceReading β K.valid (rooted u) a := by
    have eq (x : Lattice N) (i : Fin 4) (t : ℝ) :
        Adapter.literal β (wilsonFamily N β K.valid) x i a (rooted u t) =
          Adapter.literal β (wilsonFamily N β K.valid) x i a (u t) :=
      literal_anchored (Forest.anchor (u t)) _ _ _ _ _ _
    funext i x
    simp only [Tree.forceReading,eq]
  rw [he]
  exact Tree.bound K k (feasible K k hb h) hb.positive.ne' hb.factor
    (automatic_rate K hb.positive.ne' (maximizer K hb k h)) a

theorem equations (k : Tangent U A) (hb : Large K β)
    (h : ∀ t, Maximizes β c (U t) (u t)) (v w : ℂ) (φ : Grassmann N →ₗ[ℂ] ℂ)
    (x : Lattice N) (α : Fin 4) :
    HasDerivAt (fun t => φ (Tree.response β K.valid v w x α (u t)))
      (φ (Tree.symbol K β v w A x α)) 0 := by
  have he := Tree.equations K k (feasible K k hb h) hb.positive.ne' hb.factor
    (automatic_rate K hb.positive.ne' (maximizer K hb k h)) v w φ x α
  simpa only [rooted,same] using he

end ChargeLimit.Optimum
