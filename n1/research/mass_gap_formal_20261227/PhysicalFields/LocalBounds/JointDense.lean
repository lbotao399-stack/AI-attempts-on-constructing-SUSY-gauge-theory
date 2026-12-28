import LocalBounds.PositiveChart
import LocalBounds.SpinBoost
import LocalBounds.SpectralLink
import LocalBounds.DualAction
/-! The low-energy projection commutes with the spectral projection of
the transported window. This gives density with both vectors cut at once,
without presupposing a dilation bound for a general Lorentz element. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul





variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}

open Spectral

theorem Compose.transported_cut (g : Generators m)
    (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (h : SL2) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (v : H) (hv : s.P d (T h v) = T h v) :
    s.P d (T h (s.P e v)) = T h (s.P e v) := by
  obtain ⟨X,ms,μ,S,action⟩ := translation_model g pos
  let B := spinBoosts action T unit mul strong motion
  have de := physical_cut g B action hd
  have ee := physical_cut g B action he
  have hd' : MeasurableSet (low d) := measurableSet_le measurable_fst measurable_const
  have he' : MeasurableSet (low e) := measurableSet_le measurable_fst measurable_const
  let L := dualAction (spinTest h) ⁻¹' low d
  have hL : MeasurableSet L := (dual_action_continuous _).measurable hd'
  have ht (u : H) : T h (S.proj L u) = s.P d (T h u) := by
    rw [de]
    exact projection_transform action (spinTest h) (T h) (motion h) hd' u
  have hfix : S.proj L v = v := (T h).injective ((ht v).trans hv)
  rw [← ht,ee,Model.P,S.inter hL he',inter_comm,← S.inter he' hL,hfix]

theorem Compose.two_cut_ext (g : Generators m)
    (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (h : SL2) {A B : H}
    (law : ∀ e, 0 < e → ∀ u x : D, T h u = (x:H) →
      s.P e u = (u:H) → s.P e x = (x:H) → ⟪(u:H),A⟫_ℂ = ⟪(x:H),B⟫_ℂ) :
    T h A = B := by
  have fixed {d : ℝ} (hd : 0 < d) (v : H) (hv : s.P d (T h v) = T h v) :
      ⟪T h v,T h A⟫_ℂ = ⟪T h v,B⟫_ℂ := by
    have l := ((T h).continuous.tendsto v).comp (s.exhaust v)
    refine tendsto_nhds_unique ((l.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=T h A))).congr' ?_)
      (l.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=B)))
    filter_upwards with i
    let u := s.cut.core (Nat.cast_nonneg i) v
    have hx : s.P d (T h u) = T h u :=
      transported_cut g pos T unit mul strong motion h hd.le (Nat.cast_nonneg i) v hv
    let x : D := ⟨T h u, by rw [←hx];exact s.cut.domain d hd.le _⟩
    have big (z : H) {b : ℝ} (hb : 0 ≤ b) (hbi : b ≤ max d (i:ℝ)) (fz : s.P b z = z) :
        s.P (max d (i:ℝ)) z = z :=
      (congrArg (s.P _) fz.symm).trans ((s.nest hb hbi _).trans fz)
    change ⟪T h u,T h A⟫_ℂ = ⟪(x:H),B⟫_ℂ
    rw [LinearIsometryEquiv.inner_map_map]
    exact law _ (hd.trans_le (le_max_left _ _)) u x rfl
      (big _ (Nat.cast_nonneg i) (le_max_right _ _) (s.cut.core_fixed _ v))
      (big _ hd.le (le_max_left _ _) hx)
  apply ext_inner_left ℂ
  intro z
  refine tendsto_nhds_unique (((s.exhaust z).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=T h A))).congr' ?_)
    ((s.exhaust z).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=B)))
  filter_upwards [eventually_gt_atTop 0] with i hi
  obtain ⟨v,hv⟩ := (T h).surjective (s.P i z)
  have fix : s.P i (T h v) = T h v := by
    rw [hv]
    exact s.cut.core_fixed (Nat.cast_nonneg i) z
  exact hv ▸ fixed (by exact_mod_cast hi : (0:ℝ) < i) v fix

#print axioms XuGap.Compose.transported_cut
#print axioms XuGap.Compose.two_cut_ext
end XuGap
