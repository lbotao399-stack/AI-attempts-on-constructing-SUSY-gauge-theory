import LocalBounds.Regularized
import LocalBounds.A2Gap

/-!
# A second orbit from the same physical translations and energy cuts

A weakly continuous Banach family of adjointable field words gives
bounded compressions by the closed graph theorem. All smearing uses
the actual translated word. No intermediate energy projection is
inserted between factors.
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

open Continuum (Sector Motion Ops)

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Submodule ℂ H}
    {s : Sector D} {m : Motion s} {e : ℝ}

def Compose.wordBlock (s : Sector D) (W : E →ₗ[ℂ] Ops D) (e : ℝ) : E →ₗ[ℂ] Op H :=
  if he : 0 < e then
    { toFun := fun x => s.compress he.le (W x)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := by
        intro c x
        rw [map_smul W]
        ext v
        change s.P e (c • ((W x).act (s.cut.core he.le v) : H)) =
          c • s.P e ((W x).act (s.cut.core he.le v) : H)
        rw [map_smul] }
  else 0

theorem Compose.word_block_apply (W : E →ₗ[ℂ] Ops D) (he : 0 < e) (x : E) (v : H) :
    wordBlock s W e x v = s.P e ((W x).act (s.cut.core he.le v) : H) := by
  rw [wordBlock,dif_pos he]
  rfl

theorem Compose.word_block_pair (W : E →ₗ[ℂ] Ops D) (he : 0 < e) (x : E) (v w : H) :
    ⟪v,wordBlock s W e x w⟫_ℂ =
      ⟪(s.cut.core he.le v:H),((W x).act (s.cut.core he.le w) : H)⟫_ℂ := by
  rw [word_block_apply W he,← s.cut.hermitian e he.le]
  rfl

variable [CompleteSpace E]

theorem Compose.word_block_cont (s : Sector D) (W : E →ₗ[ℂ] Ops D)
    (weak : ∀ v w : D, Continuous fun x => ⟪(v:H),((W x).act w:H)⟫_ℂ) (e : ℝ) :
    Continuous (wordBlock s W e) := by
  by_cases he : 0 < e
  · apply LinearMap.continuous_of_seq_closed_graph
    intro f x Y hf hy
    ext w
    apply ext_inner_left ℂ
    intro v
    have eval : Continuous (fun T : Op H => ⟪v,T w⟫_ℂ) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    have h := (eval.tendsto Y).comp hy
    have h' := ((weak (s.cut.core he.le v) (s.cut.core he.le w)).tendsto x).comp hf
    rw [word_block_pair W he]
    exact tendsto_nhds_unique (h.congr' (Eventually.of_forall fun n =>
      word_block_pair (s := s) W he (f n) v w)) h'
  · rw [wordBlock,dif_neg he]
    exact continuous_const

def Compose.words (m : Motion s) (W : E →ₗ[ℂ] Ops D) : Orbit E (Op H) :=
  blocks m.tr (wordBlock s W)

def Compose.testedWord (m : Motion s) (W : E →ₗ[ℂ] Ops D)
    (weak : ∀ v w : D, Continuous fun x => ⟪(v:H),((W x).act w:H)⟫_ℂ)
    (e : ℝ) (f : CompactTransfer) : E →L[ℂ] Op H :=
  let B : E →L[ℂ] Op H := ⟨wordBlock s W e,word_block_cont s W weak e⟩
  let g := inverseKernel f.test
  ((words m W).read e f).mkContinuous ((∫ x, ‖g x‖) * ‖B‖) (by
    intro z
    change ‖offsetRead ((words m W).raw e z) 0 f‖ ≤ _
    unfold offsetRead
    have hb : ∀ k, ‖(words m W).raw e z k‖ ≤ ‖B‖ * ‖z‖ :=
      fun k => ((m.tr e).bound (B z) (coordinates k)).trans (B.le_opNorm z)
    have hi : Integrable (fun x => ‖g x‖ * (‖B‖ * ‖z‖)) volume :=
      g.integrable.norm.mul_const _
    refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
    · filter_upwards with x
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · rw [integral_mul_const,mul_assoc])

theorem Compose.tested_word_apply (m : Motion s) (W : E →ₗ[ℂ] Ops D)
    (weak : ∀ v w : D, Continuous fun x => ⟪(v:H),((W x).act w:H)⟫_ℂ)
    (e : ℝ) (f : CompactTransfer) (z : E) :
    testedWord m W weak e f z = (words m W).read e f z := rfl

#print axioms XuGap.Compose.word_block_apply
#print axioms XuGap.Compose.word_block_pair
#print axioms XuGap.Compose.word_block_cont
#print axioms XuGap.Compose.tested_word_apply
end XuGap
