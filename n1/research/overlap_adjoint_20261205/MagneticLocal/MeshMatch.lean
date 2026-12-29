import MeshReading
import ExactBonds

/-!
# Matching a single patch integral of finite words to the undivided local source
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}

def TaylorHistory.meshMatch (h : TaylorHistory t σ) (side : t.side t.depth = S.n)
    (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m) {b : Micro S} (Z : Chain b.side S.n) : Prop :=
  let E := patch (center v.terminal) ((S.n:ℝ)⁻¹^4)
  ∃ F : ℕ → Config S.n → ℝ,
    (∀ᶠ l in atTop, IntegrableOn (F l) E (linkMeasure S.n) ∧
      ∀ᵐ U ∂(linkMeasure S.n).restrict E, ∀ q : U ∈ E, atMesh h side v a i j q (F l U)) ∧
    Tendsto (fun l => ∫ U in E, F l U ∂linkMeasure S.n) atTop
      (𝓝 (∫ U in E, atTerminal Z (b.meshColumn a i j) U ∂linkMeasure S.n))

theorem TaylorHistory.mesh_patch (g : StableMesh (σ:=σ) v a i j) (d : h.meshMatch side v a i j Z) :
    S.volume * meshMargin S m ≤ ∫ U in patch (center v.terminal) ((S.n:ℝ)⁻¹^4),
      atTerminal Z (b.meshColumn a i j) U ∂linkMeasure S.n := by
  obtain ⟨F,terms,match₀⟩ := d
  apply ge_of_tendsto match₀
  filter_upwards [terms] with l u
  have aux : ∀ᵐ U ∂(linkMeasure S.n).restrict (patch (center v.terminal) ((S.n:ℝ)⁻¹^4)),
      meshMargin S m ≤ F l U := by
    filter_upwards [u.2,ae_restrict_mem (μ:=linkMeasure S.n) (patch_measurable _ _)] with U r q
    exact (r q).lower g
  have i₀ := setIntegral_mono_ae_restrict (μ:=linkMeasure S.n) (f:=fun _ => meshMargin S m)
    (integrable_const _).integrableOn u.1 aux
  rw [setIntegral_const,smul_eq_mul] at i₀
  exact (mul_le_mul_of_nonneg_right (haar_volume S (center v.terminal) v.terminal.chart)
    (mesh_margin_pos S m).le).trans i₀

theorem TaylorHistory.mesh_integral (g : StableMesh (σ:=σ) v a i j) (d : h.meshMatch side v a i j Z) :
    S.volume * meshMargin S m ≤ (b.meshColumn a i j).compensated := by
  rw [←terminal_original Z]
  refine (TaylorHistory.mesh_patch g d).trans ?_
  rw [← PatchTest.set_read _ (patch_measurable _ _)]
  exact PatchTest.cap _ (terminal_integrable Z _) (terminal_sign Z _)

theorem HistoryBonds.mesh_equality (z : HistoryBonds t) (first : t.side 0 = b.side)
    (side : t.side t.depth = S.n) (y : Column b) (P : PatchTest S.n) :
    P.read (atTerminal (z.through first side) y) =
    (z.tail (P.onGrid side) 0 (Nat.zero_le _)).read
      (changeGrid first (fun U => Real.exp (-b.u) * y.density U)) := by
  have t := z.account (P.onGrid side) (z.forward y first)
  rw [z.forward_loss y first,add_zero,PatchTest.read_grid] at t
  rw [← z.forward_end y first side]
  exact t.trans (congrArg _ (z.forward_start y first))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.TaylorHistory.mesh_patch
#print axioms XuGap.MagneticGrid.TaylorHistory.mesh_integral
#print axioms XuGap.MagneticGrid.HistoryBonds.mesh_equality
