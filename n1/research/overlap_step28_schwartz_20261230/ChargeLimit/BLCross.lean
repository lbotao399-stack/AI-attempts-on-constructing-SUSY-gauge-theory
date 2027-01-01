import ChargeLimit.BLGrid

/-! Commuting a forward difference through a transverse jump, including both boundary faces. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}

def shifted (G : Grid I Ω) (a : I → Ω → ℝ) (i : I) :=
  fun j x => a j (G.step i x)

def curvature (G : Grid I Ω) (a : I → Ω → ℝ) (x : Ω) (i j : I) :=
  a j x - a j (G.step i x)

lemma undo (G : Grid I Ω) (i j : I) (x : Ω) :
    (G.step j).symm (G.step i x) = G.step i ((G.step j).symm x) := by
  apply (G.step j).injective
  rw [Equiv.apply_symm_apply,G.commute j i,Equiv.apply_symm_apply]

lemma live_back (hne : i ≠ j) (h : G.live i x) : G.live i ((G.step j).symm x) := by
  apply (G.transverse hne _).mp
  rwa [Equiv.apply_symm_apply]

lemma cross (h : G.live i x) (e : i ≠ j) (a : I → Ω → ℝ) (u : Ω → ℝ) :
    G.D i (G.part a j u) x =
      G.part (G.shifted a i) j (G.D i u) x + G.curvature a x i j * G.D j u x := by
  rw [D,if_pos h]
  simp only [part,shifted,curvature,D,G.undo,G.commute j i,Equiv.apply_symm_apply,
    if_pos (live_back e h),if_pos ((G.transverse e x).mpr h),if_pos h,G.transverse (Ne.symm e)]
  split_ifs <;> ring

end ChargeLimit.Brascamp.Grid
