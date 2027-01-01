import ChargeLimit.JointLaw.Lattice

/-! Both ends of the spectrum are uniform in the lattice size. No assumption on a field-dependent inverse is involved. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}
variable {w : Face → ℝ}
open Matrix
open Haar (Square)
open Plaquette (gram_offsite)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}

omit [DecidableEq ι] in
lemma sum_sq_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < ∑ i, v i ^ 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma eigen_bounds (hg : G.IsHermitian) (hs : ∀ v : ι → ℝ,
    A * (∑ p, v p ^ 2) ≤ β * (v ⬝ᵥ (G *ᵥ v)) ∧
    β * (v ⬝ᵥ (G *ᵥ v)) ≤ B * (∑ p, v p ^ 2)) (k : ι) :
    A ≤ β * hg.eigenvalues k ∧ β * hg.eigenvalues k ≤ B := by
  have hv : (hg.eigenvectorBasis k).ofLp ≠ 0 := by
    rw [ne_eq,WithLp.ofLp_eq_zero]
    exact hg.eigenvectorBasis.orthonormal.ne_zero k
  have hp := sum_sq_pos hv
  have he := hs (hg.eigenvectorBasis k).ofLp
  rw [hg.mulVec_eigenvectorBasis,dotProduct_smul,smul_eq_mul,dotProduct,← mul_assoc] at he
  simp only [sq] at he hp
  exact ⟨le_of_mul_le_mul_right he.1 hp,le_of_mul_le_mul_right he.2 hp⟩

theorem Spectral.eigenvalues (H : Spectral c R) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N) (k : Square N) :
    H.lo ≤ β * (Plaquette.hermitian N β c).eigenvalues k ∧
    β * (Plaquette.hermitian N β c).eigenvalues k ≤ H.hi :=
  eigen_bounds _ (H.full hc hn hb hl) _

end ChargeLimit.JointLaw
