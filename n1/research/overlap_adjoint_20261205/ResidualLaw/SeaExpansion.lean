import ResidualLaw.SeaWick

/-! The exact height expansion in the physical normalization. One
vacuum Pfaffian is shared by all terms, also at degree zero. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

variable {ι : Type}

theorem sea_entry_resolve (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0)
    (t : ℝ) (b : Bool) (x y : Test r.slots) :
    (∑ s ∈ heights r U, sea_entry U t s b x y) =
      (x ᵥ* sea_kernel U t b) ⬝ᵥ y := by
  have e (S : Finset ℝ) :
      (∑ s ∈ S, sea_entry U t s b x y) =
        (x ᵥ* ((∑ s ∈ S, atom U s) * sea_kernel U t b)) ⬝ᵥ y := by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty,zero_mul,Matrix.vecMul_zero,zero_dotProduct]
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi,ih,add_mul,Matrix.vecMul_add,add_dotProduct]
      rfl
  rw [e,(heights_resolve r h).2,one_mul]

variable (f : ι × ι → r.gaugeConfig → ℝ → ℂ)
def sea_one_matching (e : List (ι × ι)) (U : r.gaugeConfig) : ℂ :=
  ∑ σ ∈ Fintype.piFinset (fun _ : Fin e.length => heights r U),
    sea_joint_product r (fun j => f (e.get j)) U σ

def sea_expansion (l : List ι) (U : r.gaugeConfig) : ℂ :=
  ((sea_wicks l).map fun e => e.1 * sea_one_matching r f e.2 U).sum

theorem sea_matching_sum (e : List (ι × ι)) (U : r.gaugeConfig) :
    sea_one_matching r f e U = (e.map fun ij => ∑ s ∈ heights r U, f ij U s).prod := by
  classical
  simp only [sea_one_matching,sea_joint_product]
  rw [Finset.sum_prod_piFinset (heights r U) (fun j s => f (e.get j) U s),← List.prod_ofFn]
  exact congrArg List.prod ((List.map_ofFn e.get (fun ij => ∑ s ∈ heights r U, f ij U s))
    |>.symm.trans (congrArg (List.map _) (List.ofFn_get e)))

theorem sea_expansion_sum (l : List ι) (U : r.gaugeConfig) :
    sea_expansion r f l U = sea_contract (fun ij => ∑ s ∈ heights r U, f ij U s) l := by
  simp only [sea_expansion,sea_matching_sum,sea_contract]

def sea_edges (t : ℝ) (b : Bool) (x : ι → SourceRow r) (ij : ι × ι) :=
  sea_mark_extension r t (fun _ _ => b) (x ij.1) (x ij.2)

include hm hm1 in
theorem sea_spectral_word (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0)
    (b : Bool) (x : ι → SourceRow r) (l : List ι) :
    sea_source U m b (letters (l.map fun i => x i U)) =
      vacuum U m * sea_expansion r (sea_edges r m b x) l U := by
  rw [sea_wick r hm hm1 U h b (fun i => x i U),sea_expansion_sum]
  simp only [sea_edges,sea_mark_active r hm hm1 _ _ _ U h,sea_entry_resolve r U h]

local notation "Z" => denominator (n:=r.geometry.n) r.beta
include hm hm1 in
theorem sea_physical_expansion (U : r.gaugeConfig) {k : ℕ} (x : Fin k → SourceRow r) :
    (-Complex.I)^k * sea_density r m U (fun i => x i U) =
      (sea_weight r m U : ℂ) * sea_expansion r (sea_edges r m true x) (List.ofFn id) U := by
  by_cases h : gaugeDensity r.beta U = 0
  · simp [sea_density,h,sea_weight_zero r m U h]
  have e := sea_spectral_word r hm hm1 U h true x (List.ofFn id)
  rw [List.map_ofFn,Function.comp_id,sea_source_word] at e
  have q : ((Z m).re : ℂ) = Z m := Complex.ext rfl (sea_real r m).symm
  rw [sea_density,sea_weight,Complex.ofReal_div,mass_cast,q]
  calc
    _ = (gaugeDensity r.beta U : ℂ) * ((-Complex.I)^k *
        fieldWord U m k (fun i => x i U)) / Z m := by ring
    _ = _ := by rw [e]; ring

#print axioms XuGap.sea_entry_resolve
#print axioms XuGap.sea_one_matching
#print axioms XuGap.sea_expansion
#print axioms XuGap.sea_matching_sum
#print axioms XuGap.sea_expansion_sum
#print axioms XuGap.sea_edges
#print axioms XuGap.sea_spectral_word
#print axioms XuGap.sea_physical_expansion
end XuGap
