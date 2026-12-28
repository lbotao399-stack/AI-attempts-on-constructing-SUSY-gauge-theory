import LocalBounds.CasimirSlots
import LocalBounds.ReferenceFrame
/-! Restrict the source and target projections to a single scalar
relation. The Casimir itself is the full right-handed operator on V.
If the scalar residual vanishes, both projections may be zero. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

variable {f : Z →ₗ[ℂ] V} {s : Finset ℕ}
    {J : ∀ k : ℕ, slotArray (2*k+3) →ₗ[ℂ] V}
    {q₀ : Module.End ℂ V} {l : V →ₗ[ℂ] ℂ}

def Compose.modeValue (s : Finset ℕ) (J : ∀ k : ℕ, slotArray (2*k+3) →ₗ[ℂ] V)
    (k : ℕ) : V := if k ∈ s then J k (middleDotted k) else 0

def Compose.modeRoot (f : Z →ₗ[ℂ] V) (s : Finset ℕ)
    (J : ∀ k : ℕ, slotArray (2*k+3) →ₗ[ℂ] V) : V :=
  f (1,0) + ∑ k ∈ s, modeValue s J k

def Compose.scalarModes (A : SL2 →* (V ≃ₗ[ℂ] V)) (q₀ : Module.End ℂ V) (b : V) : Prop :=
  (∀ r, A r b = b) ∧
  ∃ (f : Z →ₗ[ℂ] V) (s : Finset ℕ) (J : ∀ k : ℕ, slotArray (2*k+3) →ₗ[ℂ] V),
    (∀ r y, A r (f y) = f (dottedImage r y)) ∧
    (∀ k ∈ s, slotTensor A (J k)) ∧ q₀ (modeRoot f s J) = b

theorem Compose.scalar_coordinate (b : V) :
    ∃ l : V →ₗ[ℂ] ℂ, l b • b = b ∧ ∀ x, l x * l b = l x := by
  by_cases h : b = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨l,e⟩ := linear_unit h
  exact ⟨l,by simp [e]⟩

def Compose.modeProjection (poly : tensorOrbits A)
    (q₀ : Module.End ℂ V) (l : V →ₗ[ℂ] ℂ)
    (hf : ∀ r y, A r (f y) = f (dottedImage r y))
    (hJ : ∀ k ∈ s, slotTensor A (J k)) : DottedSpin V Z where
  q := q₀
  source := (l.comp q₀).smulRight (modeRoot f s J)
  target := l.smulRight (q₀ (modeRoot f s J))
  proj v := by simp only [LinearMap.smulRight_apply,LinearMap.comp_apply,map_smul]
  casimir := rightCasimir poly
  first := (l.comp q₀).smulRight (f (1,0))
  fundamental := (l.comp q₀).smulRight f
  component k := (l.comp q₀).smulRight (modeValue s J k)
  finite v := by
    refine ⟨s,?_⟩
    simp only [LinearMap.smulRight_apply,modeRoot,smul_add,Finset.smul_sum]
  small v := by
    simp only [LinearMap.smulRight_apply,map_smul,fundamental_casimir poly hf]
    exact smul_comm _ _ _
  large k v := by
    by_cases hk : k ∈ s
    · simp only [LinearMap.smulRight_apply,modeValue,if_pos hk,map_smul,middle_casimir poly (hJ k hk)]
      exact smul_comm _ _ _
    simp [modeValue,hk]

variable (poly : tensorOrbits A) (hf : ∀ r y, A r (f y) = f (dottedImage r y))
    (hJ : ∀ k ∈ s, slotTensor A (J k))

theorem Compose.mode_idempotent
    (hl : ∀ x, l x * l (q₀ (modeRoot f s J)) = l x) :
    let S := modeProjection poly q₀ l hf hJ
    (∀ x, S.source (S.source x) = S.source x) ∧ (∀ x, S.target (S.target x) = S.target x) := by
  constructor <;> intro x <;> simp only [modeProjection,LinearMap.smulRight_apply,
    LinearMap.comp_apply,map_smul,smul_eq_mul,smul_smul,hl]

theorem Compose.mode_slot {k : ℕ}
    (nz : (modeProjection poly q₀ l hf hJ).component k x ≠ 0) :
    ∃ L : slotArray (2*k+3) →ₗ[ℂ] V, slotTensor A L ∧
      (modeProjection poly q₀ l hf hJ).component k x = L (middleDotted k) := by
  have hk : k ∈ s := by
    by_contra h
    exact nz (by simp [modeProjection,modeValue,h])
  refine ⟨l (q₀ x) • J k,?_,?_⟩
  · intro r z
    rw [LinearMap.smul_apply,map_smul,hJ k hk,LinearMap.smul_apply]
  simp only [modeProjection,LinearMap.smulRight_apply,LinearMap.comp_apply,modeValue,if_pos hk,
    LinearMap.smul_apply]

#print axioms XuGap.Compose.scalar_coordinate
#print axioms XuGap.Compose.mode_idempotent
#print axioms XuGap.Compose.mode_slot
end XuGap
