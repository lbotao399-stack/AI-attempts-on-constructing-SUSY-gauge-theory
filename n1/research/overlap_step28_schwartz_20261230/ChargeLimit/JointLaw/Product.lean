import ChargeLimit.JointLaw.Extra

/-! Exact product formula for tests with equal mass in the chosen coordinate. -/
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

def factor (s : ℝ) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (τ : ℝ) (W : Fan → ℝ)
    (e : Edge (N*2)) (U : GaugeField (N*2)) :=
  Gibbs.kernel s (square e U) + extra σ i τ W e U

def product (s : ℝ) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (τ : ℝ) (W : Fan → ℝ)
    (U : GaugeField (N*2)) :=
  ∏ e ∈ pivots (N*2), factor s σ i τ W e U

lemma factor_cont (s : ℝ) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (τ : ℝ)
    (hw : Continuous W) (e : Edge (N*2)) : Continuous (factor s σ i τ W e) :=
  ((Bulk.kernel_cont _).comp (Bulk.square_cont _)).add (extra_cont _ _ _ hw _)

lemma product_cont (s : ℝ) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (τ : ℝ)
    (hw : Continuous W) (N : ℕ+) : Continuous (product (N:=N) s σ i τ W) :=
  continuous_finsetProd _ fun _ _ => factor_cont _ _ _ _ hw _

lemma Aligned.one (h : Aligned σ i p) (s : ℝ) (hw : Continuous W)
    (hm : ∀ X, average p W X = τ) (he : e ∈ pivots (N*2)) (U : GaugeField (N*2)) :
    (∫ g, factor s σ i τ W e (changeAt e g U) ∂haar) = Gibbs.gaussian s + τ := by
  have hh : Continuous (fun g => Gibbs.kernel s (g * square e U)) :=
    (Bulk.kernel_cont _).comp (continuous_id.mul continuous_const)
  have hx : Continuous (fun g => extra σ i τ W e (changeAt e g U)) :=
    (extra_cont _ _ _ hw e).comp
      ((Bulk.change_cont e).comp (continuous_const.prodMk continuous_id))
  simp only [factor,Bulk.square_pivot he]
  rw [integral_add (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),Bulk.moved,
      h.extra_integral hw hm]

theorem Aligned.law (h : Aligned σ i p) (s : ℝ) (hw : Continuous W)
    (hm : ∀ X, average p W X = τ) (N : ℕ+) :
    (∫ U, product s σ i τ W U ∂gaugeMeasure (N*2)) =
      (Gibbs.gaussian s + τ)^(3*(vertices (N*2)).card) := by
  rw [← Bulk.number]
  refine Bulk.peel (F:=factor s σ i τ W) id (priority i)
    (fun _ _ => factor_cont _ _ _ _ hw _) (fun _ he => h.one s hw hm he) ?_
  intro e he f hf hne ho U g
  rw [id_eq,factor,factor,Bulk.square_fixed he hf hne (rank_le ho)]
  by_cases hx : f ∈ marks N i
  · obtain ⟨x,hr,rfl⟩ := Finset.mem_image.mp hx
    rw [marked_extra _ _ _ _ hr,marked_extra _ _ _ _ hr,h.previous hr he ho hne]
  simp only [extra,if_neg hx]

end ChargeLimit.JointLaw
