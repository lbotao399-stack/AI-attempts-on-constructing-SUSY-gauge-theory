import LocalBounds.PhysicalPair

/-!
# Paired test motion from separate weak continuity on the common domain

With a real Banach space of tests, the closed graph theorem bounds each
one-sided energy column. An adjoint identity then gives the whole-word
compression of an ordered product, without a middle projection.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def Compose.weakFamily (F : B →ₗ[ℝ] Ops D) : Prop :=
  ∀ a b : D, Continuous fun f => ⟪(a:H),((F f).act b:H)⟫_ℂ

omit [CompleteSpace H] in
theorem Compose.weak_star {F : B →ₗ[ℝ] Ops D} (h : weakFamily F) :
    weakFamily (Ops.starRead.comp F) := by
  intro a b
  have eq : (fun f => ⟪(a:H),(((Ops.starRead.comp F) f).act b:H)⟫_ℂ) =
      fun f => conj ⟪(b:H),((F f).act a:H)⟫_ℂ := by
    funext f
    rw [inner_conj_symm]
    exact ((F f).pair a b).symm
  rw [eq]
  exact (h b a).star

def Compose.rawColumn (s : Sector D) (he : 0 ≤ e) (F : B →ₗ[ℝ] Ops D) :
    B →ₗ[ℝ] Op H where
  toFun f := s.right he (F f)
  map_add' := by intro f g; rw [map_add]; ext v; rfl
  map_smul' := by intro c f; rw [map_smul]; ext v; rfl

variable [CompleteSpace B]

theorem Compose.column_cont (s : Sector D) (he : 0 ≤ e) {F : B →ₗ[ℝ] Ops D}
    (h : weakFamily F) : Continuous (rawColumn s he F) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u f Y hu hy
  ext w
  apply s.dense.eq_of_inner_left
  intro a
  have eval : Continuous (fun T : Op H => ⟪T w,(a:H)⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have h₁ := (eval.tendsto Y).comp hy
  have h₂ := ((h a (s.cut.core he w)).star.tendsto f).comp hu
  simp only [← starRingEnd_apply, inner_conj_symm] at h₂
  exact tendsto_nhds_unique h₁ h₂

def Compose.realAdjoint : Op H →L[ℝ] Op H where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' := by
    intro c A
    rw [RingHom.id_apply,← Complex.coe_smul,← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

theorem Compose.paired (m : Motion s) (he : 0 ≤ e) (d : CompactTransfer)
    {T : Ops D} {A C : ℝ → Ops D} {X : TestOrbit T A B} {Y : TestOrbit T C B}
    (hx : weakFamily X.field) (hy : weakFamily Y.field) :
    X.Paired Y (waveRead m he d) := by
  let U : B →L[ℝ] Op H := ⟨_,column_cont s he (weak_star hx)⟩
  let V : B →L[ℝ] Op H := ⟨_,column_cont s he hy⟩
  let P := (ContinuousLinearMap.mul ℝ (Op H)).bilinearComp (realAdjoint.comp U) V
  let R := (operatorTest m e d).restrictScalars ℝ
  refine ⟨((ContinuousLinearMap.compL ℝ B (Op H) (Op H)) R).comp P,?_⟩
  intro f k
  change operatorTest m e d (ContinuousLinearMap.adjoint (s.rightStar he (X.field f)) *
    s.right he (Y.field k)) = operatorTest m e d (s.compress he (X.field f * Y.field k))
  rw [s.product]

def Compose.pairTests (m : Motion s) (he : 0 ≤ e) (d : CompactTransfer)
    {Q P T : Ops D} {x y : ℝ → SeparatedSite Q P T} (v : ℂ)
    (ax : TestOrbit T (fun t => (x t).a) B) (ay : TestOrbit T (fun t => (y t).a) B)
    (sx : TestOrbit T (fun t => ((x t).center v).s) B)
    (sy : TestOrbit T (fun t => ((y t).center v).s) B)
    (ha : weakFamily ax.field) (hb : weakFamily ay.field)
    (hc : weakFamily sx.field) (hd : weakFamily sy.field) :
    PairTests x y v (waveRead m he d) B :=
  ⟨ax,ay,sx,sy,paired m he d ha hd,paired m he d hc hb⟩

#print axioms XuGap.Compose.weak_star
#print axioms XuGap.Compose.column_cont
#print axioms XuGap.Compose.paired
end XuGap
