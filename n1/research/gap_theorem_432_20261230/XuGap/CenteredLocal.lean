import XuGap.ExcludesConstant
import XuGap.VacuumHull

/-!
# Graded locality removes a constant on smooth matrix elements

Choose one spatial ray. Every fixed translation of the ray is
eventually spacelike to a fixed bounded support. Only the ket
is approximated by local states. The adjoint of the local word
can always act on the fixed smooth bra.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {E : EnergyPieces D H}

def spaceRay (n : ℕ) : Momentum :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0,(n:ℝ),0,0]

/-- In a sum of local words, twist only the odd part when the
moving field is odd. The adjoint is that of the twisted sum. -/
structure LocalKet (D : Type*) [AddCommGroup D] [Module ℂ D] where
  word : Module.End ℂ D
  twisted : Module.End ℂ D
  adj : Module.End ℂ D

variable {T : VacuumTranslations H} {F : PointForm E}

structure CenteredLocal (T : VacuumTranslations H) (F : PointForm E) where
  embed : D →ₗ[ℂ] H
  vac : D
  omega : embed vac = T.vac
  words : Set (LocalKet D)
  dense : ∀ v : D, ∃ a : ℕ → LocalKet D, (∀ j, a j ∈ words) ∧
    Tendsto (fun j => E.p (F.m+2) ((a j).word vac - v)) atTop (𝓝 0)
  adjoint : ∀ W ∈ words, ∀ u v, ⟪embed u,embed (W.twisted v)⟫_ℂ =
    ⟪embed (W.adj u),embed v⟫_ℂ
  compact : ∀ (g : CompactTransfer) (τ : ℝ), 0 < τ →
    ∃ B : Momentum → Module.End ℂ D,
      (∀ x u v, ⟪embed u,embed (B x v)⟫_ℂ =
        spaceSmear g.f (fun y => F.read y u v) τ x) ∧
      ⟪embed vac,embed (B 0 vac)⟫_ℂ = 0 ∧
      (∀ x, embed (B x vac) = T.U x (embed (B 0 vac))) ∧
      ∀ W ∈ words, ∀ x, ∀ᶠ j : ℕ in atTop,
        B (spaceRay j+x) * W.word = W.twisted * B (spaceRay j+x)

theorem PointForm.regular (F : PointForm E) (u v : D) :
    RegularBand (fun x => F.read x u v) :=
  ⟨F.continuous u v,_,fun x => F.bound x u v⟩

variable [CompleteSpace H] (L : CenteredLocal T F) {τ : ℝ}

include L

theorem CenteredLocal.compact_constant (ht : 0 < τ) (g : CompactTransfer)
    (u : D) {W : LocalKet D} (hw : W ∈ L.words) :
    ExcludesConstant (spaceSmear g.f (fun x => F.read x u (W.word L.vac)) τ) := by
  obtain ⟨B,hb,hz,hc,hl⟩ := L.compact g τ ht
  rw [L.omega] at hz
  intro z M hm
  apply T.far_constant (w := L.embed (W.adj u)) hz spaceRay
  intro x
  filter_upwards [hl W hw x] with j hj
  have e := congrArg (fun V : Module.End ℂ D => V L.vac) hj
  change B _ (W.word L.vac) = W.twisted (B _ L.vac) at e
  rw [← hc,← L.adjoint W hw,← e,hb]
  exact hm _

theorem CenteredLocal.constant (ht : 0 < τ) (f : 𝓢(Momentum, ℂ)) (u v : D) :
    ExcludesConstant (spaceSmear f (fun x => F.read x u v) τ) := by
  obtain ⟨a,ha,hl⟩ := L.dense v
  have h (j : ℕ) := spaceSmear_schwartz (F.regular u ((a j).word L.vac)) τ
    (fun g => L.compact_constant ht g u (ha j)) f
  obtain ⟨δ,hd,he⟩ := F.approximate (a := fun _ => u)
    (u := u) (by simp) hl
  refine ExcludesConstant.limit h (δ := fun j => (∫ y, ‖f y‖) * δ j)
    (by simpa using hd.const_mul (∫ y, ‖f y‖)) ?_
  intro j x
  unfold spaceSmear
  rw [← integral_sub (spaceSmear_int (F.regular u ((a j).word L.vac)) τ f x)
    (spaceSmear_int (F.regular u v) τ f x)]
  simp_rw [← mul_sub]
  exact convolution_L1 volume _ f.integrable
    (U := fun y => F.read (x+shellShift τ y) u ((a j).word L.vac) -
        F.read (x+shellShift τ y) u v) fun _ => he j _

end XuGap
