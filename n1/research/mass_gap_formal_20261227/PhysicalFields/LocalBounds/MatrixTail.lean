import LocalBounds.RestoreBand
import LocalBounds.FieldPacket
/-! A remainder bound on pairs of common-domain vectors. The small
error at fixed positive separation may depend on the two vectors.
Only after taking the shrinking time limit do we take a band norm. -/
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

def Compose.sampleForm (F : PointFamily m Λ) (label : Bool → V → Λ) (b : V) (u v : D) : ℂ :=
  (F.point (label false b)).form u v + (F.point (label true b)).form u v

theorem Compose.sample_form_matrix (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (he : 0 < e) (b : V) (u v : H) :
    ⟪u,readFromTests (samples_physical loc h) e b v⟫_ℂ =
      sampleForm F label b (s.cut.core he.le u) (s.cut.core he.le v) := by
  have lim := sample_packet loc h he (test_op_act h b)
  have sum := (packet_label (q:=q) loc Packet.standard he (label false b)).add
    (packet_label (q:=q) loc Packet.standard he (label true b))
  have eq : readFromTests (samples_physical loc h) e b =
      (F.point (label false b)).block e + (F.point (label true b)).block e := by
    apply tendsto_nhds_unique lim
    refine sum.congr fun k => ?_
    simp only [testOp,map_add]
  rw [eq,ContinuousLinearMap.add_apply,inner_add_right,Point.matrix _ he,Point.matrix _ he]
  rfl

def Compose.formTail (s : Sector D) (W : ℝ → ℕ → Ops D) (l : ℝ → D → D → ℂ)
    (n : ℕ) (b : ℝ → ℝ) : Prop :=
  ∀ᶠ t in atTop, ∀ u v : D, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ‖⟪u,(W t k).act v⟫_ℂ - l t u v‖ ≤
      b t * ‖((1 + s.energy)^n) u‖ * ‖((1 + s.energy)^n) v‖ + ε

theorem Compose.core_cost (s : Sector D) (he : 0 ≤ e) (n : ℕ) (u : H) :
    ‖((1 + s.energy)^n) (s.cut.core he u)‖ ≤ (1 + e)^n * ‖u‖ := by
  rw [← Submodule.norm_coe,← (energy_band_core s he n u).1]
  exact ((energyBand s n e).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (energy_band_cost s n he) (norm_nonneg _))

omit [CompleteSpace H] in
theorem Compose.form_norm_bound {A : H →L[ℂ] H} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x y : H, ‖⟪x,A y⟫_ℂ‖ ≤ b * ‖x‖ * ‖y‖) :
    ‖A‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro y
  by_cases hy : A y = 0
  · rw [hy,norm_zero]
    positivity
  have c := (Complex.re_le_norm _).trans (h (A y) y)
  have h0 : (⟪A y,A y⟫_ℂ).re = ‖A y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h0,sq,mul_right_comm b] at c
  exact le_of_mul_le_mul_right c (norm_pos_iff.mpr hy)

theorem Compose.form_limit {W : ℝ → ℕ → Ops D} {l : ℝ → D → D → ℂ}
    {n : ℕ} {b : ℝ → ℝ} (tail : formTail s W l n b)
    (hb : Tendsto b atTop (𝓝 0)) (pos : ∀ᶠ t in atTop, 0 ≤ b t)
    (he : 0 < e) {X Y : ℝ → H →L[ℂ] H}
    (lim : ∀ t, Tendsto (fun k => cutAt s e (W t k)) atTop (𝓝 (X t)))
    (value : ∀ t u v, ⟪u,Y t v⟫_ℂ = l t (s.cut.core he.le u) (s.cut.core he.le v)) :
    Tendsto (fun t => X t - Y t) atTop (𝓝 0) := by
  have bound : Tendsto (fun t => b t * (1 + e)^n * (1 + e)^n) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hb.mul_const ((1 + e)^n)).mul_const ((1 + e)^n)
  refine squeeze_zero_norm' ?_ bound
  filter_upwards [tail,pos] with t ht hp
  refine form_norm_bound (by positivity) ?_
  intro u v
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,value]
  have hc : Continuous (fun a : H →L[ℂ] H => ⟪u,a v⟫_ℂ) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  have la : Tendsto (fun k => ⟪u,cutAt s e (W t k) v⟫_ℂ) atTop (𝓝 ⟪u,X t v⟫_ℂ) :=
    (hc.tendsto _).comp (lim t)
  have L := (la.sub_const (l t (s.cut.core he.le u) (s.cut.core he.le v))).norm
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto L ?_
  filter_upwards [ht (s.cut.core he.le u) (s.cut.core he.le v) ε hε] with k hk
  rw [word_matrix s he]
  refine hk.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ b t * ((1 + e)^n * ‖u‖) * ((1 + e)^n * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (core_cost s he.le n u) hp)
        (core_cost s he.le n v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms XuGap.Compose.sample_form_matrix
#print axioms XuGap.Compose.core_cost
#print axioms XuGap.Compose.form_norm_bound
#print axioms XuGap.Compose.form_limit
end XuGap
