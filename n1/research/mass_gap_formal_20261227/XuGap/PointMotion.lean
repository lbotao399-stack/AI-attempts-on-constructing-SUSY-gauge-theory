import XuGap.PrimitiveRead

/-!
# Contraction of both descent equations on the physical displacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

variable {s B : V} {y z u : WeylPair}
  (h : PointScalar F s) (a : SpecialCurl F y z B) (e : y 0 * z 1 - y 1 * z 0 = 1)

def PointMultiplet.motionD (F : PointMultiplet G V τ) (w : Momentum) : Module.End ℂ V :=
  directionRead w (fun j => F.deriv j.1 j.2)

theorem PointMultiplet.motion_read (F : PointMultiplet G V τ) (w : Momentum) (v : V) :
    F.motionD w v = directionRead w (fun j => F.deriv j.1 j.2 v) := by
  let L : Module.End ℂ V →ₗ[ℂ] V :=
    { toFun := fun T => T v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact directionRead_map L w (fun j => F.deriv j.1 j.2)

include h e in
theorem PointScalar.along (w : Momentum) :
    F.rightHook.q z (F.oneForm w y) = F.motionD w s := by
  rw [F.oneForm_read,directionRead_map,F.motion_read]
  simp only [h.column e,HookFrame.slot_p]
  rfl

include h e a in
theorem PointScalar.curl_read (w : Momentum) (k : Fin 2) :
    F.motionD w (F.polarA y k y) - F.rightHook.p k y (F.oneForm w y) =
    F.rightHook.q z (directionRead w (fun i => F.curlPart y z B i.1 k (spinUnit i.2))) := by
  rw [F.motion_read,F.oneForm_read,directionRead_map,directionRead_sub,directionRead_map]
  congr 1
  funext i
  simpa only [HookFrame.slot_p] using h.curlPart a e i.1 k (spinUnit i.2)

include h in
theorem PointScalar.ray_first (d : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1) :
    F.rightHook.q z (F.rayCurrent u) = F.rightHook.direction s u (conj u) := by
  rw [F.ray_read,HookFrame.direction_read]
  simp only [spinEval,map_add,map_smul,h.column d]

include h in
theorem PointScalar.ray_curl (d : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
    (b : SpecialCurl F (conj u) z B) (w : Momentum) :
    F.motionD w (F.rayCurrent u) =
    F.rightHook.direction (F.oneForm w (conj u)) u (conj u) +
      F.rightHook.q z (F.movingPrimitive w u z B) := by
  rw [F.ray_read,HookFrame.direction_read,PointMultiplet.movingPrimitive]
  simp only [spinEval,map_add,map_smul]
  linear_combination (norm := module)
    u 0 • h.curl_read b d w 0 + u 1 • h.curl_read b d w 1

#print axioms XuGap.PointMultiplet.motion_read
#print axioms XuGap.PointScalar.along
#print axioms XuGap.PointScalar.curl_read
#print axioms XuGap.PointScalar.ray_first
#print axioms XuGap.PointScalar.ray_curl

end XuGap
