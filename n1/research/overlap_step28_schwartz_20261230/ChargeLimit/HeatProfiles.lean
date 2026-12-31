import ChargeLimit.HeatEuclidean

/-! Recover spatial packet readings by integrating the bounded
point rows without changing the order of the operators. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

open scoped ContDiff

lemma compact_slice {f : Test} (hf : HasCompactSupport (⇑f)) (t : ℝ) :
    HasCompactSupport (⇑f ∘ assemble t) := by
  have hc : Continuous spacePart := by unfold spacePart; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image hc)
  exact fun x hx => ⟨assemble t x,subset_tsupport _ hx,assemble_space t x⟩

open Classical in
def atDate (f : Test) (t : ℝ) : Profile :=
  if hf : HasCompactSupport (⇑f) then
    (compact_slice hf t).toSchwartzMap ((f.smooth ⊤).comp (assemble_smooth t))
  else 0

lemma atDate_apply {f : Test} (hf : HasCompactSupport (⇑f)) (t : ℝ) (x : Three) :
    atDate f t x = f (assemble t x) := by
  rw [atDate,dif_pos hf]
  rfl

lemma atDate_compact {f : Test} (hf : HasCompactSupport (⇑f)) (t : ℝ) :
    HasCompactSupport (⇑(atDate f t)) := by
  rw [atDate,dif_pos hf]
  exact compact_slice hf t

namespace Rows
variable (A : Rows K) (V : Ends K) (l : Fin (n+1) → Paper.Field) [CompleteSpace E]

theorem spatial_integral (he : Scale e) (t : Times (n+1))
    {g : Fin (n+1) → Profile} (hc : ∀ i, HasCompactSupport (⇑(g i))) :
    V.read (timed K e t (fun i => (A (l i)).read e (g i))) =
      ∫ a : Places (n+1), (∏ i, g i (a i)) *
        V.read (timed K e t (fun i => (A (l i)).atPoint e (a i))) := by
  let M := fun i x => g i x • (A (l i)).atPoint e x
  have hi (i) : Integrable (M i) :=
    compact_smearing (hc i) ((A (l i)).atPoint_continuous he)
  obtain ⟨hu,h⟩ := timed_integral K e t M hi
  have hm (i) : (A (l i)).read e (g i) = ∫ a, M i a := (A (l i)).resmear he (hc i)
  simp_rw [hm]
  rw [← h,← V.read.integral_comp_comm hu]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only [M]
  rw [timed_scalar K e t (fun i => g i (a i)) (fun i => (A (l i)).atPoint e (a i)),
    map_smul,smul_eq_mul]

end Rows

def Apart {k : ℕ} (e : ℝ) (f : Fin k → Test) : Prop :=
  Scale e ∧ ∀ x : Points k, (∀ i, x i ∈ tsupport (f i)) →
    ∀ i j, i < j → e+e < x i 3 - x j 3

lemma Apart.dates {f : Fin (n+1) → Test} (h : Apart e f) {t : Times (n+1)} {a : Places (n+1)}
    (ha : packet f (configuration t a) ≠ 0) : Dates e t := by
  have hm (i) : configuration t a i ∈ tsupport (f i) :=
    subset_tsupport _ ((Finset.prod_ne_zero_iff.mp ha) i (Finset.mem_univ i))
  refine ⟨h.1,fun i => sub_pos.mpr ?_⟩
  simpa only [configuration,assemble_time] using h.2 _ hm _ _ (Fin.castSucc_lt_succ (i:=i))

end ChargeLimit.Heat
