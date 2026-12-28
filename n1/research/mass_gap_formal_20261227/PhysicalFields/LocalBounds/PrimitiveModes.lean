import LocalBounds.LadderColumns
import LocalBounds.ScalarModes
/-! The scalar target needs only one unprojected charge preimage.
Its finite decomposition and both idempotent projections are derived
on the original fields, for either the zero or nonzero target. -/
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

variable (poly : tensorOrbits A) {b : V} {k : ℕ}

theorem Compose.decompose_column (h : rightH poly x = x)
    (fixed : x ∈ undottedFixed poly) (last : (rightE poly ^ (k+1)) x = 0) :
    ∃ (f : Z →ₗ[ℂ] V) (J : ∀ i : ℕ, slotArray (2*i+3) →ₗ[ℂ] V),
      (∀ r y, A r (f y) = f (dottedImage r y)) ∧
      (∀ i ∈ Finset.range k, slotTensor A (J i)) ∧ modeRoot f (Finset.range k) J = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_one] at last
    obtain ⟨f,hf,first⟩ := first_column poly h last fixed
    exact ⟨f,fun _ => 0,hf,by simp,by simp [modeRoot,first]⟩
  | succ k ih =>
    have d : rightH poly x = ((1:ℕ):ℂ) • x := by simpa using h
    obtain ⟨high,top,c,grade,out⟩ := ladder_peel poly d last
    rw [show 1+2*(k+1) = 2*k+3 by omega] at high
    have fixed' : (rightE poly ^ (k+1)) x ∈ undottedFixed poly :=
      fixed_power poly curve_e_tangent fixed (k+1)
    obtain ⟨L,law,mid⟩ := middle_column poly high top fixed' c
    let u := c • (rightF poly ^ (k+1)) ((rightE poly ^ (k+1)) x)
    have du : rightH poly u = u := by simpa only [Nat.cast_one,one_smul] using grade
    have fu : u ∈ undottedFixed poly := (undottedFixed poly).smul_mem _
      (fixed_power poly curve_f_tangent fixed' (k+1))
    obtain ⟨f,J,hf,hJ,root⟩ := ih (x:=x-u) (by rw [map_sub,h,du])
      ((undottedFixed poly).sub_mem fixed fu) out
    refine ⟨f,Function.update J k L,hf,?_,?_⟩
    · intro i hi
      by_cases eq : i = k
      · rw [eq,Function.update_self]
        exact law
      rw [Function.update_of_ne eq]
      exact hJ i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    · rw [mode_append,root,mid]
      exact sub_add_cancel x u

include poly

theorem Compose.column_modes_iff (c : chargeColumns M A) :
    scalarModes A (M.bar 1) b ↔ (∀ r, A r b = b) ∧ ∃ x, M.bar 1 x = b := by
  constructor
  · rintro ⟨fixed,f,s,J,_,_,e⟩
    exact ⟨fixed,modeRoot f s J,e⟩
  rintro ⟨fixed,x,eq⟩
  obtain ⟨y,p,h,e,f⟩ := pure_column poly c fixed eq
  have d : rightH poly y = (1:ℂ) • y := by rw [one_smul,h]
  obtain ⟨k,last⟩ := raising_ends poly d
  have top : (rightE poly ^ (k+1)) y = 0 := by rw [pow_succ',Module.End.mul_apply,last,map_zero]
  obtain ⟨l,J,hl,hJ,root⟩ := decompose_column poly h ⟨e,f⟩ top
  exact ⟨fixed,l,Finset.range k,J,hl,hJ,by rw [root,p]⟩

theorem Compose.column_projection_iff (c : chargeColumns M A) :
    (∃ (S : DottedSpin V Z) (y : V), referenceComponents M A S y ∧
      S.q y = b ∧ S.target b = b) ↔ (∀ r, A r b = b) ∧ ∃ x, M.bar 1 x = b :=
  (scalar_modes_iff (M:=M) poly).symm.trans (column_modes_iff poly c)

#print axioms XuGap.Compose.decompose_column
#print axioms XuGap.Compose.column_modes_iff
#print axioms XuGap.Compose.column_projection_iff
end XuGap
