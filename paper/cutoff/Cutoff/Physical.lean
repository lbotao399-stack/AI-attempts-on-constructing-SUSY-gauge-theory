import Cutoff.Pairs

/-! # Explicit finite operator bounds for common renormalization and ordered smearing -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) {m : ℕ} (Z : Matrix Field Field ℂ)
    (l : Fin m → Field) (x : Fin m → Lattice N)
open Classical
attribute [local instance] opCStarAlgebra

lemma field_bound (k : Lattice N) (x : Lattice N) (b : Field) {t : ℝ}
    (h : ∀ ρ σ α, ‖contactMark k (latticeField x U (.strength ρ σ α))‖ ≤ t) :
    ‖contactMark k (latticeField x U b)‖ ≤ if b.fermionic then t else (4 : ℝ) := by
  cases b with
  | bilinear u => rw [bilinear_norm,if_neg (by simp [Field.fermionic])]
  | strength ρ σ α => rw [if_pos (by simp [Field.fermionic])]; exact h ρ σ α

theorem insertion_bound (k : Lattice N) (a : Function.Injective x) {t : ℝ}
    (h : ∀ z ρ σ α, ‖contactMark k (latticeField z U (.strength ρ σ α))‖ ≤ t) :
    ‖contactMark k (insertion Z l x U)‖ ≤
      ∏ j, ∑ b, ‖Z (l j) b‖ * (if b.fermionic then t else (4 : ℝ)) := by
  rw [separated_marks U Z l x k a]
  apply (List.norm_prod_le _).trans
  rw [List.map_ofFn,List.prod_ofFn]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
  refine (norm_sum_le ..).trans (sum_le_sum fun b _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (field_bound U _ _ _ (h _)) (norm_nonneg _)

variable (k : Lattice N) (d : ℝ) {f : SchwartzMap (Fin m → Space) ℂ} (p : TimeOrdered f)
include p

theorem smear_bound {t : ℝ}
    (h : ∀ z ρ σ α, ‖contactMark k (latticeField z U (.strength ρ σ α))‖ ≤ t) :
    ‖contactMark k (smeared Z l d f U)‖ ≤
      (∑ y : Fin m → Lattice N, ‖(d:ℂ)^(4*m) * f (fun j => position d (y j))‖) *
        ∏ j, ∑ b, ‖Z (l j) b‖ * (if b.fermionic then t else (4 : ℝ)) := by
  rw [smeared,map_sum,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  rw [map_smul,norm_smul]
  by_cases w : f (fun j => position d (y j)) = 0
  · simp [w]
  exact mul_le_mul_of_nonneg_left
    (insertion_bound U Z l y k (time_injective y d p w) h) (norm_nonneg _)

end Paper.CutComparison
end

/-! ## Bounds for the actual undivided physical readings, including singular overlap -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) {m : ℕ} (Z : Matrix Field Field ℂ)
    (l : Fin m → Field) (x : Fin m → Lattice N)
open Classical YM.CF.Vale
attribute [local instance] opCStarAlgebra

lemma beam_bound (A : FC (Single N)) (v : Phys N) :
    ‖beamZ N (acts A v)‖ ≤ ‖A‖ * ‖v‖ := by
  unfold beamZ
  refine (norm_inner_le_norm ..).trans ?_
  rw [(reference_vector N).2,one_mul]
  exact (acts A).le_opNorm _

theorem physical_bound (k : Lattice N) (O : Grassmann N) (h : Regular (fermionLinks U)) :
    ‖berezin (gaussian (onSpin chargeConj * overlap k (fermionLinks U)) * O)‖ ≤
      ‖contactMark k O‖ * ‖massIntegral N‖ := by
  obtain ⟨t⟩ := (inferInstance : Nonempty (Stun N))
  let v := coneP 1 babyM (fun i => toE (U i)) t
  have a : ‖v‖ = 1 := (cone_sea 1 babyM rfl U h t).2
  rw [ordered_cone k 1 babyM rfl U h t,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖beamZ N (acts (orderedAction k O) v)‖ ≤ _
  rw [← mark_read]
  exact (beam_bound _ v).trans (by rw [a,mul_one])

variable (d : ℝ) {f : SchwartzMap (Fin m → Space) ℂ} (p : TimeOrdered f)
include p

theorem hard_smear {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/480) (s : U ∈ hard N t) :
    ‖reading (smeared Z l d f) U‖ ≤
      (∑ y : Fin m → Lattice N, ‖(d:ℂ)^(4*m) * f (fun j => position d (y j))‖) *
        (∏ j, ∑ r, ‖Z (l j) r‖ * (if r.fermionic then t else (4 : ℝ))) * ‖massIntegral N‖ :=
  (physical_bound U (opposite N) _ (twice_regular b s)).trans
    (mul_le_mul_of_nonneg_right (smear_bound U Z l _ d p
      (fun z ρ σ α => strength_small U z _ ρ σ α a s)) (norm_nonneg _))

theorem full_smear (h : Regular (fermionLinks U)) :
    ‖reading (smeared Z l d f) U‖ ≤
      (∑ y : Fin m → Lattice N, ‖(d:ℂ)^(4*m) * f (fun j => position d (y j))‖) *
        (∏ j, ∑ r, ‖Z (l j) r‖ * (if r.fermionic then 1 else (4 : ℝ))) * ‖massIntegral N‖ :=
  (physical_bound U (opposite N) _ h).trans
    (mul_le_mul_of_nonneg_right (smear_bound U Z l _ d p
      (fun z ρ σ α => strength_le U z _ ρ σ α)) (norm_nonneg _))

end Paper.CutComparison
end
