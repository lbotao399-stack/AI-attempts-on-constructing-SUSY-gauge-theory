import XuGap.PhysicalPoint

/-!
# The uncentered radial primitive inside the unit segment

Approximate at each positive radius separately. Neither the number
of derivatives nor the constants have to stay bounded at collision.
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

structure LocalLine (C : MultipletChart Z F) (s a d b : V) : Prop where
  scalar : C.HasParity false s
  current : C.HasParity true a
  velocity : C.HasParity true d
  primitive : C.HasParity false b

def MultipletChart.plainM (C : MultipletChart Z F) (x : Spatial) (s a d b : V) :=
  C.scaledPair x b s 0 - C.scaledPair x s b 0 +
    (C.scaledPair x d a 0 + C.scaledPair x a d 0)

theorem MultipletChart.plainM_at (C : MultipletChart Z F) (x : Spatial) (s a d b : V)
    (r : ℝ) :
    C.plainM (r • x) s a d b physicalUnit = C.lineM x s a d b r := by
  funext c
  simp only [plainM,scaledPair,magnify,physicalUnit,Pi.add_apply,Pi.sub_apply,lineM,
    linePair,inv_one,one_smul,Real.rpow_zero,Complex.ofReal_one,mul_one,smul_neg]

theorem LocalLine.plain_inner (h : LocalLine C s a d b) (hx : x ≠ 0) (hu : spinRay u 0 = 1) :
    InnerSlices Z (1+‖x‖) u (C.plainM x s a d b) := by
  have l := h.scalar.uniform_zero
  have m := h.current.uniform_zero
  have n := h.velocity.uniform_zero
  have g := h.primitive.uniform_zero
  have k := ((g.pair_inner hu l hx).sub (l.pair_inner hu g hx)).add
    ((n.pair_inner hu m hx).add (m.pair_inner hu n hx))
  rw [add_zero] at k
  exact k

theorem LocalLine.interval (h : LocalLine C s a d b) (hx : x ≠ 0)
    (hu : spinRay u 0 = 1) (ht : 0 ≤ t) :
    InnerApprox Z (1+‖x‖) u (fun c => C.logM x s a d b c (-t)) := by
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have he : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have ht' : ‖r • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_left (norm_nonneg _) he
  have k := InnerApprox.fixed (h.plain_inner (smul_ne_zero hr.ne' hx) hu)
  rw [C.plainM_at] at k
  exact (k.enlarge (add_le_add_left ht' 1)).scale (r:ℂ)

#print axioms XuGap.MultipletChart.plainM_at
#print axioms XuGap.LocalLine.plain_inner
#print axioms XuGap.LocalLine.interval

end XuGap
