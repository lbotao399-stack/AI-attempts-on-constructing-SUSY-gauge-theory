import LocalBounds.WordLimit

/-!
The limiting form is determined by actual whole-word matrix elements
on the full common domain. Approximate one argument at a time, using
the domain adjoint for the second. No continuity of an unbounded
operator in the ambient Hilbert norm is assumed.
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


theorem Compose.word_on_domain (m : Motion s) (h : wholeBounds s W M n)
    (i : ℕ) (u v : D) :
    ⟪energyWeight s (n+3) u,tableValue m (wordPoint h i) 0 (energyWeight s (n+3) v)⟫_ℂ =
      ⟪u,(W i).act v⟫_ℂ := by
  let T := tableValue m (wordPoint h i) 0
  let L := energyWeight s (n+3)
  have one {d : ℝ} (hd : 0 < d) (v : D) (hv : s.P d v = (v:H)) :
      ⟪L u,T (L v)⟫_ℂ = ⟪u,(W i).act v⟫_ℂ := by
    refine tendsto_nhds_unique ((weight_limit (n+3) s u).inner (𝕜:=ℂ)
      (tendsto_const_nhds (x := T (L v))))
      (((s.trunc_limit u).inner (𝕜:=ℂ) (tendsto_const_nhds (x := (W i).act v))).congr' ?_)
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop d)] with k hk hkd
    have h₀ : 0 < (k:ℝ) := hd.trans hkd
    have hv' : s.P k v = (v:H) := by
      calc
        _ = s.P k (s.P d v) := by rw [hv]
        _ = _ := (s.nest hd.le hkd.le _).trans hv
    exact (table_on_band m (wordPoint h i) h₀ (u := s.trunc k u)
      (by rw [s.trunc_cut hk];exact s.cut.core_fixed h₀.le u) hv').symm
  have a := (W i).dagger.pair
  rw [Ops.involution] at a
  rw [← a]
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := L u)).inner (𝕜:=ℂ)
    ((T.continuous.tendsto _).comp (weight_limit (n+3) s v)))
    (((tendsto_const_nhds (x := (W i).dagger.act u)).inner (𝕜:=ℂ) (s.trunc_limit v)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [a]
  have h₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  exact (one h₀ (s.trunc k v) (by rw [s.trunc_cut hk];exact s.cut.core_fixed h₀.le v)).symm

theorem Compose.word_form_limit (m : Motion s) (h : wholeBounds s W M n) (u v : D) :
    Tendsto (fun i => ⟪u,(W i).act v⟫_ℂ) atTop (𝓝 ((limitPoint m h).form u v)) := by
  let L : (OpH) →L[ℂ] ℂ := (innerSL ℂ (energyWeight s (n+3) u)).comp
    (ContinuousLinearMap.apply ℂ H (energyWeight s (n+3) v))
  exact ((L.continuous.tendsto _).comp (word_table_limit m h)).congr'
    (Eventually.of_forall fun i => word_on_domain m h i u v)

#print axioms XuGap.Compose.word_on_domain
#print axioms XuGap.Compose.word_form_limit
end XuGap
