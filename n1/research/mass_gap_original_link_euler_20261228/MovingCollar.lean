import XuGap.PathIntegral
import XuGap.PathMatrix
import XuGap.ActualU1GaugeContinuityU01

/-!
# Moving the original two-bump collar

Both zero and positive weights use the same smooth extension by zero.
The Haar integral is the nested integral of the finite regulator.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
open ActualU1GaugeContinuityU01

theorem smooth_original_bump {u : ℝ × X → Mat2} (h : PathC1 u p) :
    PathC1 (fun z => cutoffBump (u z)) p := by
  have he : cutoffBump = fun M => expNegInvGlue (1 - (240:ℝ)^2 * (2-traceReal M)) := by
    funext M
    unfold cutoffBump expNegInvGlue
    split_ifs <;> first | rfl | linarith
  rw [he]
  exact ((pathC1_const _).sub ((pathC1_const _).mul
    ((pathC1_const _).sub h.traceReal))).smooth (expNegInvGlue.contDiff (n := 1)).contDiffAt

theorem smooth_original_collar [CompactSpace X] [FirstCountableTopology X]
    {u : ℝ × X → Mat2} (h : ∀ q, PathC1 u q) :
    PathC1 (fun z => collar (u z)) p := by
  let f (q : ℝ × X × SU2) := cutoffBump (fundamental q.2.2) *
    cutoffBump (star (u (q.1,q.2.1)) * fundamental q.2.2)
  refine pathC1_integral (f := f) gaugeHaar (fun q => ?_)
  have hs : PathC1 (fun z : ℝ × X × SU2 => fundamental z.2.2) q :=
    pathC1_static (w := fun pair : X × SU2 => fundamental pair.2)
      (fundamental_continuous.comp continuous_snd).continuousAt
  have hu : PathC1 (fun z : ℝ × X × SU2 => u (z.1,z.2.1)) q :=
    PathC1.pull (g := Prod.fst) (h _) continuousAt_fst
  exact (smooth_original_bump hs).mul (smooth_original_bump (hu.star.mul hs))

theorem smooth_original_weight [CompactSpace X] [FirstCountableTopology X]
    {u : ℝ × X → Mat2} (h : ∀ q, PathC1 u q) (β : ℝ) :
    PathC1 (fun z => plaquetteWeight β (u z)) p :=
  (((pathC1_const (β/2)).mul (h p).traceReal).smooth
    (Real.contDiff_exp (n := 1)).contDiffAt).mul (smooth_original_collar h)

variable {n : ℕ} [NeZero n] {U : ℝ × X → Config n}

def LinkRegular {n : ℕ} (U : ℝ × X → Config n) : Prop :=
  ∀ p l, PathC1 (fun z => fundamental (U z l)) p

theorem LinkRegular.face (h : LinkRegular U) (x : Site n) (i j : Fin 4) :
    PathC1 (fun z => plaquette (U z) x i j) p :=
  (((h p (x,i)).mul (h p (advance x i,j))).mul
    (h p (advance x j,i)).star).mul (h p (x,j)).star

theorem LinkRegular.density [CompactSpace X] [FirstCountableTopology X]
    (h : LinkRegular U) (β : ℝ) : PathC1 (fun z => gaugeDensity β (U z)) p := by
  unfold gaugeDensity
  refine pathC1_prod _ (fun x _ => pathC1_prod _ (fun i _ => pathC1_prod _ (fun j _ => ?_)))
  exact pathC1_ite _ (smooth_original_weight (fun _ => h.face x i j) β) (pathC1_const _)

end XuGap

#print axioms XuGap.smooth_original_bump
#print axioms XuGap.smooth_original_collar
#print axioms XuGap.smooth_original_weight
#print axioms XuGap.LinkRegular.face
#print axioms XuGap.LinkRegular.density
