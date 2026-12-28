import LocalBounds.WordBounds
import LocalBounds.TableRead

/-!
View an entire product as an energy form, then sum its matrix over the
original energy shells after weighting both indices. The proof of
summability is uniform in the time-resolution index.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H


theorem Compose.word_matrix (s : Sector D) (he : 0 < e) (A : Ops D) (x y : H) :
    ⟪x,cutAt s e A y⟫_ℂ = ⟪s.cut.core he.le x,A.act (s.cut.core he.le y)⟫_ℂ := by
  rw [cutAt,dif_pos he]
  exact (s.cut.hermitian e he.le x (A.act (s.cut.core he.le y))).symm

def Compose.wordPoint (h : wholeBounds s W M n) (j : ℕ) : Point s where
  cost := M
  order := n
  nonneg := h.1
  form := {
    toFun u := {
      toFun v := ⟪u,(W j).act v⟫_ℂ
      map_add' v w := by rw [map_add,inner_add_right]
      map_smul' c v := by rw [map_smul,inner_smul_right]; rfl }
    map_add' u v := by ext w; exact inner_add_left _ _ _
    map_smul' c u := by ext v; exact inner_smul_left _ _ _ }
  poly e he u v hu hv := by
    have a := word_matrix s he (W j) u v
    rw [show s.cut.core he.le u = u from Subtype.ext hu,
        show s.cut.core he.le v = v from Subtype.ext hv] at a
    change ‖⟪u,(W j).act v⟫_ℂ‖ ≤ _
    rw [← a]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((cutAt s e (W j)).le_of_opNorm_le ((h.2 e he).2 j) v) (norm_nonneg _)).trans_eq ?_
    rw [Submodule.norm_coe,Submodule.norm_coe]
    ring

theorem Compose.word_point_block (h : wholeBounds s W M n) (j : ℕ) (he : 0 < e) :
    (wordPoint h j).block e = cutAt s e (W j) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [Point.matrix _ he,word_matrix s he]
  rfl

theorem Compose.word_table_term (m : Motion s) (h : wholeBounds s W M n) (p : ℕ × ℕ) :
    CauchySeq (fun j => tableTerm m (wordPoint h j) 0 p) := by
  let e := Chart.cap p.1 p.2
  obtain ⟨U,hU⟩ := cauchySeq_tendsto_of_complete (h.2 e (Chart.cap_pos p.1 p.2)).1
  have k : Continuous (fun V : OpH => tableWeight (n+3) p • (s.panel p.1 * V * s.panel p.2)) := by
    fun_prop
  refine Tendsto.cauchySeq (((k.tendsto U).comp hU).congr' (Eventually.of_forall fun j => ?_))
  simp only [Function.comp_apply,tableTerm,Chart.matrix,Chart.spacetime,id_eq,
    Translations.origin,word_point_block h j (Chart.cap_pos p.1 p.2)]
  rfl

theorem Compose.word_table_bound (m : Motion s) (h : wholeBounds s W M n) (j : ℕ) (p : ℕ × ℕ) :
    ‖tableTerm m (wordPoint h j) 0 p‖ ≤ M * 2^n * tableBound p := by
  let A := wordPoint h j
  exact table_weigh (Chart.cost_nonneg A) ((Chart.spacetime.point m A p.1 p.2 0).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2])
      (Nat.le_succ _)) (Chart.cost_nonneg A)))

def Compose.wordTable (m : Motion s) (h : wholeBounds s W M n) : OpH :=
  ∑' p, limUnder atTop (fun j => tableTerm m (wordPoint h j) 0 p)

theorem Compose.word_table_limit (m : Motion s) (h : wholeBounds s W M n) :
    Tendsto (fun j => tableValue m (wordPoint h j) 0) atTop (𝓝 (wordTable m h)) := by
  exact tendsto_tsum_of_dominated_convergence
    (f := fun j p => tableTerm m (wordPoint h j) 0 p)
    (table_summable.mul_left (M*2^n)) (fun p => cauchy_lim (word_table_term m h p))
    (Eventually.of_forall fun j p => word_table_bound m h j p)

#print axioms XuGap.Compose.word_matrix
#print axioms XuGap.Compose.word_point_block
#print axioms XuGap.Compose.word_table_term
#print axioms XuGap.Compose.word_table_bound
#print axioms XuGap.Compose.word_table_limit
end XuGap
