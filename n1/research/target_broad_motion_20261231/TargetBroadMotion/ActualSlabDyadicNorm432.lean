import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Native exact dyadic energy argument behind original Operators
§3 (18),(19). The operator is initially only a linear map on the
actual word pre-Hilbert carrier, not bounded by assumption. The
actual many-separated alternating slab moments pay its norm. -/
namespace ActualSlab
open Complex Filter
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

/-- Positive dyadic moments with actual fixed exterior factor C
force the sharp exponential base. A finite C may depend on the
chosen word, not on dyadic depth. -/
theorem dyadic_moment_root (b : ℕ → ℝ) (D C : ℝ)
    (hD : 0<D) (hb : ∀ i,0≤b i)
    (hstep : ∀ i,b i^2≤b (i+1))
    (hmom : ∀ᶠ i in atTop,b i≤C*(D^2)^(2^i : ℕ)) :
    b 0≤D^2 := by
  have hiter (i : ℕ) : (b 0)^(2^i : ℕ)≤b i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (hb 0) _) ih 2).trans (hstep i)
  by_contra hne
  have hlt : D^2<b 0 := lt_of_not_ge hne
  have hratio : 1<b 0/D^2 := (one_lt_div₀ (sq_pos_of_pos hD)).2 hlt
  have hlim : Tendsto (fun i : ℕ=>(b 0/D^2)^(2^i : ℕ)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hratio).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show 1<(2:ℕ) by norm_num))
  have hbad : ∀ᶠ i in atTop, (b 0/D^2)^(2^i : ℕ)≤C := by
    filter_upwards [hmom] with i hi
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos (sq_pos_of_pos hD) _)).2 ((hiter i).trans hi)
  obtain ⟨i,hi1,hi2⟩ := (hbad.and (hlim.eventually_gt_atTop C)).exists
  exact (not_lt_of_ge hi1) hi2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A and its actual reflected shifted adjoint are on the word core.
No completeness or boundedness is used in the adjoint calculation. -/
def slabB (A Astar : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := Astar*A

private theorem slabB_symmetric (A Astar : H →ₗ[ℂ] H)
    (hadj : ∀ x y, ⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ) (x y : H) :
    ⟪x,slabB A Astar y⟫_ℂ=⟪slabB A Astar x,y⟫_ℂ := by
  change ⟪x,Astar (A y)⟫_ℂ=⟪Astar (A x),y⟫_ℂ
  calc
    _ = ⟪A x,A y⟫_ℂ := (hadj x (A y)).symm
    _ = _ := by
      have h := congrArg (starRingEnd ℂ) (hadj y (A x))
      simpa only [inner_conj_symm] using h

private theorem symmetric_pow (B : H →ₗ[ℂ] H)
    (hs : ∀ x y, ⟪x,B y⟫_ℂ=⟪B x,y⟫_ℂ) (n : ℕ) (x y : H) :
    ⟪x,(B^n) y⟫_ℂ=⟪(B^n) x,y⟫_ℂ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    calc
      ⟪x,(B^(n+1)) y⟫_ℂ = ⟪x,(B^n) (B y)⟫_ℂ := by rw [pow_succ,Module.End.mul_apply]
      _ = ⟪(B^n) x,B y⟫_ℂ := ih x (B y)
      _ = ⟪B ((B^n) x),y⟫_ℂ := hs _ _
      _ = ⟪(B^(n+1)) x,y⟫_ℂ := by rw [pow_succ',Module.End.mul_apply]

/-- The literal dyadic B^{2^i} expectation is a positive scalar
and obeys the Cauchy recurrence on unit vectors. -/
theorem actualSlabDyadicRecurrence (A Astar : H →ₗ[ℂ] H)
    (hadj : ∀ x y, ⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ) (ψ : H) (hψ : ‖ψ‖=1) :
    let b := fun i : ℕ=> (⟪ψ,((slabB A Astar)^(2^i : ℕ)) ψ⟫_ℂ).re
    (∀ i,0≤b i) ∧ (∀ i,b i^2≤b (i+1)) ∧ b 0=‖A ψ‖^2 := by
  let B := slabB A Astar
  let b := fun i : ℕ=> (⟪ψ,(B^(2^i : ℕ)) ψ⟫_ℂ).re
  have hb0 : b 0=‖A ψ‖^2 := by
    change (⟪ψ,(B^(2^0:ℕ)) ψ⟫_ℂ).re=_
    simp only [pow_zero,pow_one,B,slabB,Module.End.mul_apply]
    rw [← hadj ψ (A ψ)]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (A ψ)).symm
  have hnext (i : ℕ) : b (i+1)=‖(B^(2^i : ℕ)) ψ‖^2 := by
    change (⟪ψ,(B^(2^(i+1):ℕ)) ψ⟫_ℂ).re=_
    rw [pow_succ (2:ℕ) i, pow_mul,pow_two,Module.End.mul_apply,
      symmetric_pow B (slabB_symmetric A Astar hadj)]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  have hp (i : ℕ) : 0≤b i := by
    cases i with
    | zero => rw [hb0]; exact sq_nonneg _
    | succ i => rw [hnext]; exact sq_nonneg _
  refine ⟨hp,?_,hb0⟩
  intro i
  change b i ^ 2 ≤ b (i + 1)
  rw [hnext]
  have hh : b i≤‖(B^(2^i : ℕ)) ψ‖ := by
    have hle : (⟪ψ,(B^(2^i : ℕ)) ψ⟫_ℂ).re ≤ ‖ψ‖ * ‖(B^(2^i : ℕ)) ψ‖ :=
      re_inner_le_norm (𝕜:=ℂ) ψ ((B^(2^i : ℕ)) ψ)
    simpa only [b,hψ,one_mul] using hle
  exact pow_le_pow_left₀ (hp i) hh 2

/-- Original (18),(19), unit normalized word core. The moment
bound is the literal actual alternating slab expectation, supplied
by the finite same-law many-separated bound and fixed exterior
word constant. -/
theorem actualSlabUnitNorm (A Astar : H →ₗ[ℂ] H)
    (hadj : ∀ x y, ⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ)
    (D : ℝ) (hD : 0<D) (ψ : H) (hψ : ‖ψ‖=1)
    (mom : ∃ C : ℝ, ∀ᶠ i in atTop,
      (⟪ψ,((slabB A Astar)^(2^i : ℕ)) ψ⟫_ℂ).re≤C*(D^2)^(2^i : ℕ)) :
    ‖A ψ‖≤D := by
  obtain ⟨C,hC⟩ := mom
  obtain ⟨hb,hs,h0⟩ := actualSlabDyadicRecurrence A Astar hadj ψ hψ
  have hh := dyadic_moment_root
    (fun i=>(⟪ψ,((slabB A Astar)^(2^i : ℕ)) ψ⟫_ℂ).re)
      D C hD hb hs hC
  dsimp only at h0
  rw [h0] at hh
  nlinarith [norm_nonneg (A ψ),hD.le]

/-- Bounded operator estimate on the entire word core, derived
from the actual many-slab read on each unit vector. C may vary
with the fixed exterior word, but D does not. -/
theorem actualSlabCoreNorm (A Astar : H →ₗ[ℂ] H)
    (hadj : ∀ x y, ⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ)
    (D : ℝ) (hD : 0<D)
    (mom : ∀ ψ,‖ψ‖=1 → ∃ C : ℝ, ∀ᶠ i in atTop,
      (⟪ψ,((slabB A Astar)^(2^i : ℕ)) ψ⟫_ℂ).re≤C*(D^2)^(2^i : ℕ)) :
    ∀ ψ, ‖A ψ‖≤D*‖ψ‖ := by
  intro ψ
  by_cases hz : ψ=0
  · simp [hz]
  · have hp : 0<‖ψ‖ := norm_pos_iff.mpr hz
    let χ : H := ((‖ψ‖⁻¹:ℝ):ℂ) • ψ
    have hχ : ‖χ‖=1 := by
      simp [χ,norm_smul,hp.ne']
    have h := actualSlabUnitNorm A Astar hadj D hD χ hχ (mom χ hχ)
    change ‖A (((‖ψ‖⁻¹:ℝ):ℂ) • ψ)‖≤D at h
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at h
    exact (div_le_iff₀ hp).mp h

end
end ActualSlab
