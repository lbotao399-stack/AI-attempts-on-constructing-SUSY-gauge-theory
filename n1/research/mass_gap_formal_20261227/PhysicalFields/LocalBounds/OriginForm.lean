import LocalBounds.SmearGap
/-! Finite-band operators determined uniquely by their unprojected real
compact tests. This step works also for non-Hermitian fields. -/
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
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H


variable {φ : Fields m hookTests Λ}
    {A B : hookTests.compact → Module.End ℂ D} {X Y : H →L[ℂ] H}

theorem Compose.orbit_integrable (m : Motion s) (e : ℝ) (f : hookTests.compact)
    (X : Op H) :
    Integrable (fun t => hookTests.val f t • (m.tr e).orbit X t) :=
  ((hookTests.smooth f).continuous.smul ((m.tr e).differentiable X).continuous).integrable_of_hasCompactSupport
    (show HasCompactSupport (hookTests.val f) from f.property).smul_right

def Compose.orbitAverage (m : Motion s) (e : ℝ) (f : hookTests.compact) :
    Op H →ₗ[ℂ] Op H where
  toFun X := ∫ t, hookTests.val f t • (m.tr e).orbit X t
  map_add' X Y := by
    simp only [Translations.orbit,mul_add,add_mul,smul_add]
    exact integral_add (orbit_integrable m e f X) (orbit_integrable m e f Y)
  map_smul' c X := by
    simp only [Translations.orbit,mul_smul_comm,smul_mul_assoc,RingHom.id_apply,
      smul_comm (hookTests.val f _)]
    exact integral_smul _ _

def Compose.testEntry (m : Motion s) (he : 0 < e)
    (A : hookTests.compact → Module.End ℂ D) (X : Op H) : Prop :=
  ∀ f : hookTests.compact, ∀ u v : H, ⟪u,orbitAverage m e f X v⟫_ℂ =
    ⟪s.cut.core he.le u,A f (s.cut.core he.le v)⟫_ℂ

theorem Compose.entry_label (φ : Fields m hookTests Λ) (he : 0 < e) (i : Λ) :
    testEntry m he (fun f => φ.smear i f) ((φ.point i).block e) := by
  intro f u v
  have h : orbitAverage m e f ((φ.point i).block e) = s.compress he.le (φ.read i f) :=
    (φ.test i e he f f.property).symm
  rw [h,φ.read_eq i f.property]
  change ⟪u,s.P e (φ.smear i f (s.cut.core he.le v):H)⟫_ℂ = _
  rw [← s.cut.hermitian e he.le]
  rfl

theorem Compose.entry_add {he : 0 < e} (hx : testEntry m he A X) (hy : testEntry m he B Y) :
    testEntry m he (A+B) (X+Y) := by
  intro f u v
  simp only [map_add,Pi.add_apply,LinearMap.add_apply,ContinuousLinearMap.add_apply,
    inner_add_right,hx f u v,hy f u v]

theorem Compose.entry_smul {he : 0 < e} (hx : testEntry m he A X) (c : ℂ) :
    testEntry m he (c • A) (c • X) := by
  intro f u v
  simp only [map_smul,Pi.smul_apply,LinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_smul_right,hx f u v]

theorem Compose.entry_packet {he : 0 < e} (h : testEntry m he A X)
    (a : Packet) (k : ℕ) (u v : H) :
    ⟪u,a.p.test ((m.tr e).orbit X) k v⟫_ℂ =
      ⟪s.cut.core he.le u,A ⟨_,a.valid hookTests k⟩ (s.cut.core he.le v)⟫_ℂ := by
  rw [a.integrate hookTests]
  exact h ⟨_,a.valid hookTests k⟩ u v

theorem Compose.entry_unique {he : 0 < e} (hx : testEntry m he A X) (hy : testEntry m he A Y) :
    X = Y := by
  have lim (Z : Op H) : Tendsto (Packet.standard.p.test ((m.tr e).orbit Z)) atTop (𝓝 Z) := by
    have h := Packet.standard.p.point ((m.tr e).differentiable Z).continuous ((m.tr e).bound Z)
    rwa [(m.tr e).origin] at h
  refine tendsto_nhds_unique ((lim X).congr' ?_) (lim Y)
  filter_upwards with k
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [entry_packet hx,entry_packet hy]

#print axioms XuGap.Compose.orbit_integrable
#print axioms XuGap.Compose.entry_label
#print axioms XuGap.Compose.entry_add
#print axioms XuGap.Compose.entry_smul
#print axioms XuGap.Compose.entry_packet
#print axioms XuGap.Compose.entry_unique
end XuGap
