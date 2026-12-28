import LocalBounds.ModeProjection
/-! For finite tensor orbits, the global dotted projections required
by the older interface are equivalent to one scalar primitive with a
finite list of symmetric tensor coefficients. -/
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

variable {b y : V} {S : DottedSpin V Z}

theorem Compose.modes_reference (poly : tensorOrbits A)
    (h : scalarModes A (M.bar 1) b) :
    ∃ (S : DottedSpin V Z) (y : V), referenceComponents M A S y ∧
      S.q y = b ∧ S.target b = b ∧ S.casimir = rightCasimir poly ∧
      (∀ x, S.source (S.source x) = S.source x) ∧
      (∀ x, S.target (S.target x) = S.target x) := by
  obtain ⟨fixed,f,s₀,J,hf,hJ,qeq⟩ := h
  obtain ⟨l,fix,idem⟩ := scalar_coordinate b
  let S := modeProjection poly (M.bar 1) l hf hJ
  refine ⟨S,modeRoot f s₀ J,?_,qeq,?_,rfl,
    mode_idempotent poly hf hJ (by rw [qeq]; exact idem)⟩
  · refine ⟨rfl,?_,casimir_commute poly,fun _ => rfl,?_,?_⟩
    · intro r
      change A r (M.bar 1 (modeRoot f s₀ J)) = M.bar 1 (modeRoot f s₀ J)
      rw [qeq,fixed]
    · intro r x z
      change A r (l (M.bar 1 x) • f z) = l (M.bar 1 x) • f (dottedImage r z)
      rw [map_smul,hf]
    exact fun k hk => mode_slot poly hf hJ hk
  change l b • M.bar 1 (modeRoot f s₀ J) = b
  rw [qeq,fix]

theorem Compose.reference_modes (h : referenceComponents M A S y)
    (fixed : S.target (S.q y) = S.q y) :
    scalarModes A (M.bar 1) (S.q y) := by
  obtain ⟨s₀,finite⟩ := S.finite y
  have all (k : ℕ) : ∃ J : slotArray (2*k+3) →ₗ[ℂ] V,
      slotTensor A J ∧ S.component k y = J (middleDotted k) := by
    by_cases hz : S.component k y = 0
    · exact ⟨0,fun r z => by simp,by simpa using hz⟩
    exact h.2.2.2.2.2 k hz
  choose J law eq using all
  refine ⟨h.2.1,S.fundamental y,s₀,J,fun r => h.2.2.2.2.1 r y,fun k _ => law k,?_⟩
  have source : modeRoot (S.fundamental y) s₀ J = S.source y := by
    rw [modeRoot,finite,h.2.2.2.1]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
    rw [modeValue,if_pos hk,eq]
  rw [source,← h.1,S.proj,fixed]

theorem Compose.scalar_modes_iff (poly : tensorOrbits A) :
    scalarModes A (M.bar 1) b ↔
      ∃ (S : DottedSpin V Z) (y : V), referenceComponents M A S y ∧
        S.q y = b ∧ S.target b = b := by
  constructor
  · intro h
    obtain ⟨S,y,ref,eq,fixed,_⟩ := modes_reference poly h
    exact ⟨S,y,ref,eq,fixed⟩
  rintro ⟨S,y,h,rfl,fixed⟩
  exact reference_modes h fixed

#print axioms XuGap.Compose.modes_reference
#print axioms XuGap.Compose.reference_modes
#print axioms XuGap.Compose.scalar_modes_iff
end XuGap
