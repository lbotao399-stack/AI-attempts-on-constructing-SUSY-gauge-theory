import LocalBounds.DualTensor
import LocalBounds.Domain

/-!
# From primary smearings to the physical hook

Compactly supported tests only. The input identifications are those
of the unprojected two-tensor and the axial vector with its upper
index. The first derivative of any point field is interpreted as the
negative derivative on its real test. No identity about a projected
field or a spectral compression is required.
-/

noncomputable section
namespace XuGap.PhysicalHook
open Hook (I)
open Continuum (Sector Ops Motion Generators Fields Packet Currents hookTests)
open D1

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 4800

variable {H V τ Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ H} {A : Superalgebra U}
  {s : Sector U} {m : Motion s} {B : Fields m hookTests Λ}
  (M : PointMultiplet A V τ) (C : Currents B)

private def actionMap (U : Submodule ℂ H) : Ops U →ₗ[ℝ] Module.End ℂ U where
  toFun := Continuum.Ops.act
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem compactD (i : I) {f : Hook.S} (hf : f ∈ Hook.compactTests) :
    Hook.D i f ∈ Hook.compactTests :=
  ((show HasCompactSupport f.val from hf).fderiv ℝ).comp_left
    (g := fun l : Hook.X →L[ℝ] ℝ => l (Hook.e i)) rfl

def test (u : τ) : V →ₗ[ℂ] Module.End ℂ U := M.smear u false + M.smear u true

/-- The signed phase of the axial real field is fixed by this identification.
The two stress indices are lower, the current in Hook.dual is upper. -/
structure Primaries (encode : Hook.S → τ) (T : Vec → Vec → V) : Prop where
  derivative : ∀ f ∈ Hook.compactTests, ∀ i x,
    tested M (encode f) (partialField M i x) = -tested M (encode (Hook.D i f)) x
  stress : ∀ f ∈ Hook.compactTests, ∀ j k,
    tested M (encode f) (cart2 T j k) = (C.T j k f).act
  axial : ∀ f ∈ Hook.compactTests, ∀ j,
    tested M (encode f) (cart (D1.J M) j) = Hook.sg j • (C.J j f).act

variable {M C} {encode : Hook.S → τ} {T : Vec → Vec → V}

private theorem testedDerivative (p : Primaries M C encode T) {f : Hook.S}
    (hf : f ∈ Hook.compactTests) (i : I) (x : V) :
    test M (encode f) (partialField M i x) = -test M (encode (Hook.D i f)) x :=
  p.derivative f hf i x

private theorem raisedRead (p : Primaries M C encode T) {f : Hook.S}
    (hf : f ∈ Hook.compactTests) (r t : I) :
    test M (encode f) (DualTensor.raised M r t) =
      -(actionMap U) (C.J t (Hook.U r f)) := by
  have h : test M (encode (Hook.D r f)) (cart (D1.J M) t) =
      Hook.sg t • (actionMap U) (C.J t (Hook.D r f)) := p.axial _ (compactD r hf) t
  have hs : Hook.sg t * Hook.sg t = 1 := by unfold Hook.sg; split <;> norm_num
  have hu : Hook.U r f = Hook.sg r • Hook.D r f := rfl
  rw [DualTensor.raised,map_smul,map_smul,testedDerivative p hf,h,hu,map_smul,map_smul]
  simp only [Cartesian.real_scale,smul_neg,smul_smul (Hook.sg t),hs,one_smul]

theorem dualRead (p : Primaries M C encode T) {f : Hook.S}
    (hf : f ∈ Hook.compactTests) (i j : I) :
    test M (encode f) (DualTensor.volume (DualTensor.raised M) i j) =
      (actionMap U) (Hook.dual C.J i j f) := by
  simp only [DualTensor.volume,map_sum,map_smul,raisedRead p hf]
  simp only [Cartesian.real_scale,
    map_sum,map_smul,smul_neg,Finset.sum_neg_distrib,Hook.dual,LinearMap.neg_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_neg]

theorem rawRead (p : Primaries M C encode T) {f : Hook.S} (hf : f ∈ Hook.compactTests)
    (o : Bool) (κ : ℝ) (i j k : I) :
    test M (encode f) (cart3 (D1.raw M o κ T) i j k) =
      -(actionMap U) (C.T j k (Hook.D i f)) -
      (sign o * coeff o κ) • (actionMap U) (Hook.dual C.J i j (Hook.D k f)) := by
  have h : test M (encode (Hook.D i f)) (cart2 T j k) =
      (actionMap U) (C.T j k (Hook.D i f)) := p.stress _ (compactD i hf) j k
  rw [DualTensor.raw_cart,map_add,map_smul,testedDerivative p hf,h,testedDerivative p hf,
    map_smul,dualRead p (compactD k hf) i j]
  rw [smul_neg,smul_smul,← Complex.ofReal_mul,mul_comm (coeff o κ),sub_eq_add_neg]
  exact congrArg (fun x : Module.End ℂ U => -(actionMap U) (C.T j k (Hook.D i f)) + -x)
    (Cartesian.real_scale (sign o * coeff o κ) ((actionMap U) (Hook.dual C.J i j (Hook.D k f))))

theorem component (p : Primaries M C encode T) {f : Hook.S} (hf : f ∈ Hook.compactTests)
    (o : Bool) (κ : ℝ) (i j k : I) :
    D1.tested M (encode f) (cart3 (D1.project (D1.raw M o κ T)) i j k) =
      (C.Z (sign o * coeff o κ) (i,j,k) f).act := by
  let L := test M (encode f)
  change L (cart3 (D1.project (D1.raw M o κ T)) i j k) =
    (actionMap U) (Hook.field C.T C.J (sign o * coeff o κ) (Transpose.single (i,j,k) f))
  rw [Cartesian.map_project,Cartesian.project_cart,Hook.field_map,Transpose.field_single]
  have a : cart3 (fun u v w => L (D1.raw M o κ T u v w)) =
      fun a b d => -(actionMap U) (C.T b d (Hook.D a f)) -
        (sign o * coeff o κ) • (actionMap U) (Hook.dual C.J a b (Hook.D d f)) := by
    funext a b d
    rw [← Cartesian.map_three L (D1.raw M o κ T)]
    exact rawRead p hf o κ a b d
  rw [a]
  have hd (a b : I) (g : Hook.S) : Hook.dual (fun s => (actionMap U).comp (C.J s)) a b g =
      (actionMap U) (Hook.dual C.J a b g) := by
    simp only [Hook.dual,LinearMap.sum_apply,LinearMap.neg_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,map_neg,map_sum,map_smul]
  simp only [hd,LinearMap.comp_apply]

theorem probes (a : Packet) (χ : V) (o : Bool) (κ : ℝ)
    (p : Primaries M C encode (D1.fzTensor M κ χ))
    {r : EnergyCut (A.P 0) s.P} (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M r ht.le)
    (same : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n)) :
    ∀ t, ∀ ht : 0 < t, ∀ n i,
      D1.tested M ((F t ht).test n) (Compose.polarization M χ o κ i) =
        (C.Z (D1.sign o * D1.coeff o κ) i (a.probe hookTests n)).act := by
  intro t ht n i
  rw [same]
  exact component p (a.valid hookTests n) o κ i.1 i.2.1 i.2.2

#print axioms XuGap.PhysicalHook.dualRead
#print axioms XuGap.PhysicalHook.rawRead
#print axioms XuGap.PhysicalHook.component
#print axioms XuGap.PhysicalHook.probes
end XuGap.PhysicalHook
