import SectorGap.CompactChart
import LatticeGap.Nonfree

/-!
# Bounded point kernels for weak commutators

Move the fixed operator to the other side. The test on the remaining
field enters by integration against a bounded continuous function.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.Local

variable {T : Theory}

def Kernel (F : Test → ℂ) (k : E4 → ℂ) : Prop :=
  Continuous k ∧ (∃ C : ℝ, ∀ x, ‖k x‖ ≤ C) ∧ ∀ f, F f = ∫ x, f x * k x

variable {F G : Test → ℂ} {k l : E4 → ℂ}

theorem Kernel.integrable (h : Kernel F k) (f : Test) : Integrable fun x => f x * k x := by
  obtain ⟨c,⟨C,b⟩,_⟩ := h
  refine (f.integrable.norm.mul_const C).mono' (f.continuous.mul c).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (b x) (norm_nonneg _)

theorem Kernel.sub (a : Kernel F k) (b : Kernel G l) :
    Kernel (fun f => F f - G f) (fun x => k x - l x) := by
  obtain ⟨C,hC⟩ := a.2.1
  obtain ⟨D,hD⟩ := b.2.1
  refine ⟨a.1.sub b.1,⟨C+D,fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩,?_⟩
  intro f
  simp only [mul_sub,integral_sub (a.integrable f) (b.integrable f),a.2.2,b.2.2]

theorem Kernel.scale (a : Kernel F k) (c : ℂ) :
    Kernel (fun f => F f * c) (fun x => k x * c) := by
  obtain ⟨C,hC⟩ := a.2.1
  refine ⟨a.1.mul continuous_const,⟨C * ‖c‖,?_⟩,?_⟩
  · intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  intro f
  simp only [← mul_assoc,integral_mul_const,a.2.2]

theorem Kernel.extend (a : Kernel F k) (b : Kernel G l)
    (h : ∀ f : Test, HasCompactSupport f → F f = G f) (g : Test) : F g = G g := by
  have e := WardLib.ModelPinned.read_unique a.1 b.1 fun f hf =>
    (a.2.2 f).symm.trans ((h f hf).trans (b.2.2 f))
  rw [a.2.2,b.2.2,e]

theorem kernel_field (h : SYM T) (V : T.L) (w v : T.U.smooth) :
    ∃ k, Kernel (fun f => ⟪(w : T.H),(T.field V f v : T.H)⟫_ℂ) k := by
  obtain ⟨N,C,Φ,b,read⟩ := CompactChart.point T h V
  refine ⟨_,(read w v).1,⟨C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖,?_⟩,
    (read w v).2⟩
  intro x
  simpa only [Point.energy_move] using b (T.U.move (-x) w) (T.U.move (-x) v)

def weak (V : T.L) (A : Module.End ℂ T.U.smooth) (w v : T.U.smooth) (f : Test) :=
  ⟪(w : T.H),((T.field V f * A - A * T.field V f) v : T.H)⟫_ℂ

theorem kernel_weak (h : SYM T) (V : T.L) {A B : Module.End ℂ T.U.smooth}
    (adj : IsAdj A B) (w v : T.U.smooth) : ∃ k, Kernel (weak V A w v) k := by
  obtain ⟨k,e⟩ := kernel_field h V w (A v)
  obtain ⟨l,d⟩ := kernel_field h V (B w) v
  refine ⟨fun x => k x - l x,?_⟩
  have a : weak V A w v = fun f =>
      ⟪(w : T.H),(T.field V f (A v) : T.H)⟫_ℂ -
      ⟪(B w : T.H),(T.field V f v : T.H)⟫_ℂ := by
    funext f
    rw [weak,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,Submodule.coe_sub,
      inner_sub_right,adj]
  rw [a]
  exact e.sub d

def Scalar (A : Module.End ℂ T.U.smooth) := A = mean T A • (1 : Module.End ℂ T.U.smooth)

theorem Scalar.neg {A : Module.End ℂ T.U.smooth} (a : Scalar A) : Scalar (-A) := by
  have e : mean T (-A) = -mean T A := by simp [mean]
  rw [Scalar,e]
  exact (congrArg Neg.neg a).trans (neg_smul (mean T A) (1 : Module.End ℂ T.U.smooth)).symm

theorem scalar_extend (h : SYM T) (V : T.L) {A B : Module.End ℂ T.U.smooth} (adj : IsAdj A B)
    (hc : ∀ f : Test, HasCompactSupport f → Scalar (T.field V f * A - A * T.field V f))
    (f : Test) : Scalar (T.field V f * A - A * T.field V f) := by
  refine LinearMap.ext fun v => ext_inner_smooth fun w => ?_
  obtain ⟨k,a⟩ := kernel_weak h V adj w v
  obtain ⟨l,b⟩ := kernel_weak h V adj T.Ω T.Ω
  rw [LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul,inner_smul_right]
  apply a.extend (b.scale ⟪(w : T.H),(v : T.H)⟫_ℂ)
  intro g hg
  have eq : T.field V g * A - A * T.field V g =
      mean T (T.field V g * A - A * T.field V g) • (1 : Module.End ℂ T.U.smooth) := hc g hg
  change ⟪(w : T.H),((T.field V g * A - A * T.field V g) v : T.H)⟫_ℂ =
    mean T (T.field V g * A - A * T.field V g) * _
  conv_lhs => rw [eq,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul,inner_smul_right]

end SectorGap.Local

#print axioms SectorGap.Local.scalar_extend
