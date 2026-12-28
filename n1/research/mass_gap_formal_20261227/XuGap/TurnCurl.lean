import XuGap.PolarRotation

/-!
# Transport of the single exceptional component by a spatial spin rotation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

variable {u : WeylPair} {T : Module.End ℂ V}

/-- Only the columns used in the special component are needed.
The charge on the current is the first column. On B it is the second. -/
structure CurrentTurn (F : PointMultiplet G V τ) (u : WeylPair) (T : Module.End ℂ V) : Prop where
  even : SingleParity F false (T F.Bstar)
  first : ∀ v, T (F.bar 0 v) = F.rightHook.q (conj u) (T v)
  second : ∀ v, T (F.bar 1 v) = F.rightHook.q (spinPartner (conj u)) (T v)
  j₀ : T (F.J 0 0) = spinEval u (fun k => F.rightHook.j k (conj u))
  j₁ : T (F.J 1 0) = spinEval (spinPartner u) (fun k => F.rightHook.j k (conj u))
  p₀ : ∀ v, T (F.deriv 0 0 v) = F.rightHook.direction (T v) u (conj u)
  p₁ : ∀ v, T (F.deriv 1 0 v) = F.rightHook.direction (T v) (spinPartner u) (conj u)

theorem spinEval_map (L : Module.End ℂ V) (u : WeylPair) (v : Fin 2 → V) :
    L (spinEval u v) = spinEval u (fun i => L (v i)) := by
  simp only [spinEval,map_add,map_smul]

theorem spinEval_wedge (p : Fin 2 → Module.End ℂ V) (v : Fin 2 → V)
    (hu : spinRay u 0 = 1) :
    spinEval (spinPartner u) (fun k => p k (spinEval u v)) -
    spinEval u (fun k => p k (spinEval (spinPartner u) v)) = p 1 (v 0) - p 0 (v 1) := by
  calc
    _ = (u 0 * spinPartner u 1 - u 1 * spinPartner u 0) • (p 1 (v 0) - p 0 (v 1)) := by
      simp only [spinEval,map_add,map_smul]
      module
    _ = _ := by rw [spinPartner_det hu,one_smul]

theorem CurrentTurn.special (A : CurrentTurn F u T) (hu : spinRay u 0 = 1) (hc : F.cX ≠ 0) :
    SpecialCurl F (conj u) (spinPartner (conj u)) (T F.Bstar) := by
  refine ⟨A.even,?_⟩
  have r := congrArg T F.curl_eq
  rw [map_sub,A.p₁,A.p₀,A.second,A.first,A.first,A.j₀,A.j₁,map_smul,map_smul,
    spinEval_map,spinEval_map,HookFrame.direction_read,HookFrame.direction_read] at r
  have w := spinEval_wedge (fun k => F.rightHook.p k (conj u))
    (fun i => F.rightHook.q (conj u) (F.rightHook.j i (conj u))) hu
  rw [w] at r
  have b : -1/(2*F.cX) * (-2 * F.cX) = 1 := by field_simp
  simp only [PointMultiplet.polarA,map_smul,← smul_sub,r,smul_smul,b,one_smul]

#print axioms XuGap.spinEval_map
#print axioms XuGap.spinEval_wedge
#print axioms XuGap.CurrentTurn.special

end XuGap
