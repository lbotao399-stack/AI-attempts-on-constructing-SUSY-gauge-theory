import LocalBounds.WeakPacket
/-! Fix the dual at labels whose actual form is symmetric. Other
labels retain the given involution. The field, parity, action and
index set are unchanged. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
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
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

def Compose.symmetricLabel (F : PointFamily m Λ) (i : Λ) : Prop :=
  ∀ u v, (F.point i).form u v = conj ((F.point i).form v u)

theorem Compose.symmetric_iff (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (i : Λ) :
    symmetricLabel F i ↔ ∀ f : hookTests.compact,
      CoreAdjoint (F.read g q.positive hookTests i f).act (F.read g q.positive hookTests i f).act := by
  constructor
  · intro h f u v
    let φ := F.build g q.positive hookTests loc
    change ⟪φ.smear i f u,v⟫_ℂ = ⟪u,φ.smear i f v⟫_ℂ
    rw [φ.paired,φ.weak,φ.weak]
    apply integral_congr_ae
    filter_upwards with t
    apply congrArg ((hookTests.val f t : ℂ) * ·)
    change ((F.point (F.dual i)).regular).form _ _ = ((F.point i).regular).form _ _
    rw [←reg,←reg,F.conjugate]
    exact (h _ _).symm
  · intro h u v
    apply tendsto_nhds_unique (weak_label (q:=q) reg loc Packet.standard i u v)
    refine ((continuous_star.tendsto _).comp
      (weak_label (q:=q) reg loc Packet.standard i v u)).congr' ?_
    filter_upwards with n
    change conj ⟪v, _⟫_ℂ = _
    rw [inner_conj_symm,h]

theorem Compose.symmetric_dual (F : PointFamily m Λ) (i : Λ) :
    symmetricLabel F (F.dual i) ↔ symmetricLabel F i := by
  unfold symmetricLabel
  simp only [F.conjugate,starRingEnd_self_apply]
  exact ⟨fun h u v => (h u v).symm,fun h u v => (h u v).symm⟩

def Compose.fixedDual (F : PointFamily m Λ) (i : Λ) : Λ := by
  classical
  exact if symmetricLabel F i then i else F.dual i

theorem Compose.fixed_real {i : Λ} (h : symmetricLabel F i) : fixedDual F i = i := by
  unfold fixedDual
  rw [if_pos h]

def Compose.realFamily (F : PointFamily m Λ) : PointFamily m Λ where
  grade := F.grade
  motion := F.motion
  parity := F.parity
  dual := fixedDual F
  involutive i := by
    unfold fixedDual
    by_cases h : symmetricLabel F i
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg (mt (symmetric_dual F i).mp h),F.involutive i]
  parity_dual i := by
    unfold fixedDual
    split
    · rfl
    · exact F.parity_dual _
  point := F.point
  conjugate i u v := by
    unfold fixedDual
    split
    · rename_i h
      exact h u v
    · exact F.conjugate _ _ _
  graded := F.graded

#print axioms XuGap.Compose.symmetric_iff
#print axioms XuGap.Compose.symmetric_dual
#print axioms XuGap.Compose.fixed_real
end XuGap
