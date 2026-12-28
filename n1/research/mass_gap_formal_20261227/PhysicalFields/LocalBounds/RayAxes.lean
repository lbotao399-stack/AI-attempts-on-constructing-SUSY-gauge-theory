import LocalBounds.CenterGrade
/-! Identify the physical rotation slots and the laboratory boost.
Angular equivariance is imposed on unintegrated coefficients.
Parity and degree of the sum of both point primitives then follow. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}

variable {Ω E₀ E₁ I W U J : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {D₀ : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V Z}
    {K : UnitGradient D₀ S P (Op H)} {fp : FinitePart}
    {R₀ : RotationFields V} {β : PointBoost R₀.q}
    {A' : RotationTests U} {φ : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J} {d : DottedFrame S z R₀.q}

def Compose.rayColumn (z : Z) : Fin 2 → ℂ := ![conj z.1,conj z.2]

def Compose.fieldSlots (M : PointMultiplet q.physical V τ) (R₀ : RotationFields V) (z : Z) : Prop :=
  R₀.q = D1.barz M (perp z) ∧ ∀ i, R₀.p i = UniformGradient.pz M z i

theorem Compose.field_direction (slots : fieldSlots M R₀ z) :
    R₀.along (rayColumn z) = rayStep M z := by
  rw [RotationFields.along,Fin.sum_univ_two,slots.2,slots.2]
  rfl

def Compose.fieldAxes (A : SL2 →* (V ≃ₗ[ℂ] V)) (z : Z) {Q : Module.End ℂ V}
    (β : PointBoost Q) : Prop :=
  (∀ x, β.parity x = A spinCenter x) ∧
    ∀ e ∈ Ioc (0:ℝ) 1, ∀ x, β.act (Real.log e⁻¹) x =
      A (spinTranspose (spinBoost (rayAxis z) e)) x

theorem Compose.axes_eigen {Q : Module.End ℂ V} {B₀ : PointBoost Q} (axes : fieldAxes A z B₀)
    (degree : B₀.Weight j x) : slotEigen A (rayAxis z) j x := by
  intro e he
  rw [← axes.2 e he,degree,smul_smul,packetWeight,← Complex.ofReal_mul,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_smul]

theorem Compose.axes_even {Q : Module.End ℂ V} {B₀ : PointBoost Q} (axes : fieldAxes A z B₀)
    (stat : slotStatistics M encode A) (par : B₀.parity x = x) :
    pureSample M encode false x :=
  stat false x (by rw [← axes.1,par]; simp [Continuum.sign])

variable (C : CollisionDescent K fp d (rayColumn z) β shell)
    (G : AngularMotion D₀ K.N z (R₀.along (rayColumn z)) R₀.q)

def Compose.angularSymmetry (G : AngularMotion D₀ K.N z (R₀.along (rayColumn z)) R₀.q)
    (β : PointBoost R₀.q) (w₀ : Ω) : Prop :=
  (∀ b k, β.parity (G.M.field b k) = G.M.field b k) ∧
  ∀ t, ∃ (L : Module.End ℂ E₁) (B B' : Module.End ℂ E₀),
    (∀ b, D₀.d (L b) = B (D₀.d b)) ∧
    (∀ b, D₀.d (LinearMap.adjoint L b) = B' (D₀.d b)) ∧ B (D₀.ev w₀) = D₀.ev w₀ ∧
    ∀ b k, β.act t (G.M.field b k) = (Real.exp (t*2) : ℂ) • G.M.field (L b) k

theorem Compose.two_primitives (axes : fieldAxes A z β)
    (stat : slotStatistics M encode A) (stable : angularSymmetry G β K.w) :
    (∀ y ∈ ({C.primitive, G.primitive fp K.w} : Set V), pureSample M encode false y) ∧
    pureSample M encode false (C.primitive + G.primitive fp K.w) ∧
    slotEigen A (rayAxis z) 2 (C.primitive + G.primitive fp K.w) := by
  have k := G.point_weights fp K.w β stable.1 stable.2
  refine ⟨?_,axes_even axes stat ?_,axes_eigen axes ?_⟩
  · rintro y (rfl | hy)
    · exact axes_even axes stat C.weights.1
    rw [Set.mem_singleton_iff.mp hy]
    exact axes_even axes stat k.1
  · rw [map_add,C.weights.1,k.1]
  · intro t
    rw [map_add,C.weights.2,k.2,smul_add]

#print axioms XuGap.Compose.field_direction
#print axioms XuGap.Compose.axes_eigen
#print axioms XuGap.Compose.axes_even
#print axioms XuGap.Compose.two_primitives
end XuGap
