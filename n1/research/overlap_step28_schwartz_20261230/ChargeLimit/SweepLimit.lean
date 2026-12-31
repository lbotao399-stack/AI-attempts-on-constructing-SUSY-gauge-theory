import ChargeLimit.Sweep

/-! Convergence of the swept squares. Two dominated convergence
arguments do not require a uniform rate for the sectorwise mean
ergodic theorem. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Ordered.BasicData
open GNS GNS.Realization Physical Cells

variable {E : Data} (h : BasicData E)
include h

lemma sweep_inner (v : Formal) (n : ℕ) :
    Tendsto (fun j => square E.moment (sweep v n j)) atTop
      (𝓝 (radiusSquare E.moment v n)) := by
  rw [← h.number (kinBase h.baseModel),radiusSquare,(sweep_tend h.baseModel v n).limUnder_eq]
  exact sweep_tend h.baseModel v n

lemma sweep_upper (v : Formal) (n j : ℕ) :
    ‖square E.moment (sweep v n j)‖ ≤ sweepCost * square E.moment v := by
  rw [← h.number (kinBase h.baseModel)]
  exact sweep_bound h.baseModel v n j

lemma sweep_outer (v : Formal) : Tendsto (radiusSquare E.moment v) atTop
    (𝓝 (‖readSum E.moment v‖^2)) := by
  let W := h.baseModel
  let A := (translations W).average (tile standard)
  have hu : ‖h.model.vacuum‖ = 1 := h.pre.vacuum_unit
  have he := h.numbers.ergodic
  rw [← h.number (kinBase W)] at he ⊢
  have ha := average_center W he (tile standard) v
  let m := vacuumNumber (kinBase W)
  have hv (n : ℕ) : A n (evaluation (kinBase W) (ket [])) = h.model.vacuum := by
    rw [evaluation_ket]
    exact (translations W).average_fixed (tile_integral standard) n
      (v:=h.model.vacuum) (fun x => W.vacuum_invariant x 1)
  have ht : Tendsto (fun n => A n (evaluation (kinBase W) v)) atTop
      (𝓝 (readSum m v • h.model.vacuum)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero,← tendsto_zero_iff_norm_tendsto_zero,read_gram]
    change Tendsto (fun n => A n (evaluation (kinBase W) (center (entry m) v))) _ _ at ha
    simp only [center,map_sub,map_smul,hv] at ha
    exact ha
  have hx := ht.norm.pow 2
  rw [norm_smul,hu,mul_one] at hx
  exact hx.congr' (Eventually.of_forall fun n => (sweep_tend W v n).limUnder_eq.symm)

end ChargeLimit.Ordered.BasicData

namespace ChargeLimit.GNS
open Ordered
variable {S : Type*} [MeasurableSpace S] {P : Measure S}
    {D : S → Data} {b : Physical.Word → ℂ} {v : Formal}

theorem sweep_of_moments (hs : ∀ᵐ s ∂P, BasicData (D s))
    (hv : Integrable (fun s => square (D s).moment v) P)
    (hm : ∀ n j, MeanValue P
      (fun s => gram (entry (D s).moment) (sweep v n j) (sweep v n j))
      (gram (entry b) (sweep v n j) (sweep v n j))) :
    (∀ n, Tendsto (fun j => square b (sweep v n j)) atTop
      (𝓝 (∫ s, radiusSquare (D s).moment v n ∂P))) ∧
    Tendsto (fun n => ∫ s, radiusSquare (D s).moment v n ∂P) atTop
      (𝓝 (∫ s, ‖readSum (D s).moment v‖^2 ∂P)) := by
  have he (n j : ℕ) : (∫ s, square (D s).moment (sweep v n j) ∂P) =
      square b (sweep v n j) :=
    (integral_re (hm n j).integrable).trans (congrArg Complex.re (hm n j).mean)
  let U (s : S) := sweepCost * square (D s).moment v
  have hu : Integrable U P := hv.const_mul _
  have hi (n j : ℕ) : AEStronglyMeasurable
      (fun s => square (D s).moment (sweep v n j)) P := (hm n j).integrable.re.1
  have ht (n : ℕ) : ∀ᵐ s ∂P, Tendsto (fun j => square (D s).moment (sweep v n j)) atTop
      (𝓝 (radiusSquare (D s).moment v n)) := hs.mono fun _ g => g.sweep_inner v n
  constructor
  · intro n
    simp_rw [← he]
    exact tendsto_integral_of_dominated_convergence U (hi n) hu
      (fun j => hs.mono fun _ g => g.sweep_upper v n j) (ht n)
  · refine tendsto_integral_of_dominated_convergence U
      (fun n => aestronglyMeasurable_of_tendsto_ae atTop (hi n) (ht n)) hu ?_
      (hs.mono fun _ g => g.sweep_outer v)
    intro n
    filter_upwards [hs] with s g
    exact le_of_tendsto (g.sweep_inner v n).norm
      (Eventually.of_forall fun j => g.sweep_upper v n j)

theorem CompactMean.sweep_limit (h : CompactMean P (fun s => (D s).moment) b)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) (hv : v ∈ compactSums) :
    (∀ n, Tendsto (fun j => square b (sweep v n j)) atTop
      (𝓝 (∫ s, radiusSquare (D s).moment v n ∂P))) ∧
    Tendsto (fun n => ∫ s, radiusSquare (D s).moment v n ∂P) atTop
      (𝓝 (∫ s, ‖readSum (D s).moment v‖^2 ∂P)) :=
  sweep_of_moments hs (h.form hv hv).integrable.re
    (fun n j => h.form (sweep_compact hv n j) (sweep_compact hv n j))

end ChargeLimit.GNS
