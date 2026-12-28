import LocalBounds.SampleEigen
import LocalBounds.QuarticDegree
/-! Raw dotted coefficients with the product index convention.
The finite-dimensional span uses actual monomials of one spinor.
There is no auxiliary family of operator-valued multilinear forms. -/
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

abbrev Compose.slotArray (n : ℕ) := Fin 1 × Fin (n+1) → ℂ

def Compose.slotPower (n : ℕ) (z : Z) : slotArray n :=
  fun i => z.1^(n-i.2.val) * z.2^i.2.val

def Compose.slotTensor (A : SL2 →* (V ≃ₗ[ℂ] V)) {n : ℕ}
    (L : slotArray n →ₗ[ℂ] V) : Prop :=
  ∀ h z, A h (L (slotPower n z)) = L (slotPower n (dottedImage h z))

def Compose.spinCenter : SL2 :=
  ⟨-(1 : Mat2),by simp [Matrix.det_fin_two]⟩

theorem Compose.central_dotted (z : Z) : dottedImage spinCenter z = (-1:ℂ) • z := by
  apply Prod.ext <;> simp [dottedImage,pullSpinor,spinTranspose,spinCenter,spinorProduct]

theorem Compose.slot_scale (n : ℕ) (z : Z) (d : ℂ) :
    slotPower n (d • z) = d^n • slotPower n z := by
  funext i
  simp only [slotPower,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow]
  rw [mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel (by omega : i.2.val ≤ n)]

def Compose.flattenDotted (n : ℕ) : BoostCover.Tensor 0 n →ₗ[ℂ] slotArray n where
  toFun f i := f i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Compose.slot_power_span (n : ℕ) (U : Set ℂ) (ho : IsOpen U) (hu : U.Nonempty)
    (L : slotArray n →ₗ[ℂ] V) (N : Submodule ℂ V)
    (h : ∀ c ∈ U, L (slotPower n (1,conj c)) ∈ N) (y : slotArray n) : L y ∈ N := by
  have le : Submodule.span ℂ (BoostCover.extreme 0 n '' U) ≤
      N.comap (L.comp (flattenDotted n)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    change L (flattenDotted n (BoostCover.extreme 0 n c)) ∈ N
    have eq : flattenDotted n (BoostCover.extreme 0 n c) = slotPower n (1,conj c) := by
      funext i
      simp [flattenDotted,BoostCover.extreme,slotPower,Subsingleton.elim i.1 (0:Fin 1)]
    rw [eq]
    exact h c hc
  rw [BoostCover.extreme_span ho hu] at le
  exact le (Submodule.mem_top (x := fun i j => y (i,j)))

variable {k : ℕ} {L₀ : slotArray k →ₗ[ℂ] V}

theorem Compose.slot_power_weight (h : slotTensor A L₀) (hz : direction z 0 = 1) :
    slotEigen A (rayAxis z) ((k:ℝ)/2) (L₀ (slotPower k z)) := by
  intro e he
  rw [h,dottedImage,spin_transpose_twice,← map_smul,← packet_power,← slot_scale,
    boost_eigenline hz he.1]

theorem Compose.slot_power_central (h : slotTensor A L₀) (odd : Odd k) (z : Z) :
    A spinCenter (L₀ (slotPower k z)) = - L₀ (slotPower k z) := by
  rw [h,central_dotted,slot_scale,odd.neg_one_pow,map_smul,neg_one_smul]

theorem Compose.slot_orbit_range (h : slotTensor A L₀) (r : SL2)
    (hx : x ∈ LinearMap.range L₀) : A r x ∈ LinearMap.range L₀ := by
  obtain ⟨y,rfl⟩ := hx
  refine slot_power_span k Set.univ isOpen_univ Set.univ_nonempty L₀
    ((LinearMap.range L₀).comap (A r).toLinearMap) ?_ y
  intro c _
  exact ⟨_,(h r (1,conj c)).symm⟩

#print axioms XuGap.Compose.central_dotted
#print axioms XuGap.Compose.slot_scale
#print axioms XuGap.Compose.slot_power_span
#print axioms XuGap.Compose.slot_power_weight
#print axioms XuGap.Compose.slot_power_central
#print axioms XuGap.Compose.slot_orbit_range
end XuGap
