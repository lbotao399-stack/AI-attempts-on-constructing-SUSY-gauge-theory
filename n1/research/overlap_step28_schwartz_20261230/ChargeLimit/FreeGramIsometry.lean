import ChargeLimit.FreeGramMirror
import ChargeLimit.FreeGramBare

/-! Reflection is an isometry on entries and does not hide a singular unreflected table. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

variable {A B : Table}

def reflected (a : Cube.Input) : Cube.Input := (a.1,mate a.2)

lemma adj_entry (A : Table) (a b : Cube.Input) :
    adj A a b = parity a.2 * (A (reflected a) b / (clock a.1 * clock b.1)) := by
  obtain ⟨d,α⟩ := a
  simp only [adj,Matrix.of_apply,reflection_entry,mate_entry,reflected]
  simp [ite_mul]

theorem adj_error (A B : Table) (a b : Cube.Input) :
    ‖adj A a b - adj B a b‖ = ‖A (reflected a) b - B (reflected a) b‖ := by
  rw [adj_entry,adj_entry,← mul_sub,← sub_div,norm_mul,parity_norm,one_mul,norm_div,
    norm_mul,clock_norm,clock_norm,one_mul,div_one]

lemma adj_mul (A : Table) (v : Row) (a : Cube.Input) :
    (adj A *ᵥ (fun b => clock b.1 * v b)) a =
      parity a.2 / clock a.1 * (A *ᵥ v) (reflected a) := by
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,adj_entry]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := clock_ne b.1
  field_simp

theorem recover_unit (h : IsUnit (adj A)) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit] at h ⊢
  intro u v he
  have hh : adj A *ᵥ (fun b => clock b.1 * u b) =
      adj A *ᵥ (fun b => clock b.1 * v b) := by
    funext a
    rw [adj_mul,adj_mul,he]
  exact funext fun b => mul_left_cancel₀ (clock_ne _) (congrFun (h hh) b)

theorem bare_unit (hg : Near g (1/24)) : IsUnit (bare g) := by
  apply recover_unit
  rw [recover hg.toProbe]
  exact nonsingular (estimate hg)

end ChargeLimit.FreeGram
