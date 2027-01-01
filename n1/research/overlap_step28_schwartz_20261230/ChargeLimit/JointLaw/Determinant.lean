import ChargeLimit.JointLaw.Eigenvalue
import ChargeLimit.PlaquetteChiral

/-! Quantitative determinant bounds on the actual signed two-point matrix in either Weyl sector. -/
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

open Plaquette (twoPoint chiralize)

theorem Spectral.determinant (H : Spectral c R) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N) :
    H.lo^(6*N.val^4) ≤ (β • Plaquette.gram N β c).det ∧
    (β • Plaquette.gram N β c).det ≤ H.hi^(6*N.val^4) := by
  let D := Plaquette.hermitian N β c
  have he : (β • Plaquette.gram N β c).det = ∏ k, β * D.eigenvalues k := by
    rw [Matrix.det_smul,D.det_eq_prod_eigenvalues,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ]
    simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [he,← Plaquette.card,← Finset.card_univ,← Finset.prod_const,← Finset.prod_const]
  have hv := H.eigenvalues hc hn hb hl
  exact ⟨Finset.prod_le_prod (fun _ _ => H.pos.le) (fun k _ => (hv k).1),
    Finset.prod_le_prod (fun k _ => H.pos.le.trans (hv k).1) (fun k _ => (hv k).2)⟩

theorem chiral_scale (hc : IsCutoff c) (hw : Finite.IndexWindow N c) (β : ℝ) (s : Bool) :
    (β:ℂ) • twoPoint N β c s = chiralize s (β • Plaquette.gram N β c) := by
  rw [Plaquette.twoPoint_eq hc hw]
  ext i j : 1
  rw [Matrix.smul_apply,Plaquette.chiralize_apply,Plaquette.chiralize_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

theorem Spectral.chiral_det (H : Spectral c R) (hc : IsCutoff c) (hw : Finite.IndexWindow N c)
    (hn : 2 ≤ N.val) (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N) (s : Bool) :
    H.lo^(12*N.val^4) ≤ ‖((β:ℂ) • twoPoint N β c s).det‖ ∧
    ‖((β:ℂ) • twoPoint N β c s).det‖ ≤ H.hi^(12*N.val^4) := by
  obtain ⟨hl',hu⟩ := H.determinant hc hn hb hl
  have ht := pow_pos H.pos (6*N.val^4)
  rw [chiral_scale hc hw,Plaquette.chiralize_det,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (ht.le.trans hl'),show 12*N.val^4 = 6*N.val^4*2 by ring,
    pow_mul H.lo (6*N.val^4),pow_mul H.hi (6*N.val^4)]
  exact ⟨pow_le_pow_left₀ ht.le hl' 2,pow_le_pow_left₀ (ht.le.trans hl') hu 2⟩

end ChargeLimit.JointLaw
