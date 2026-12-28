import LocalBounds.PacketCore
/-! Covariance of the scalar primary on finite bands. For each pair subtract a
vacuum pair with the very same inner product. The additive identity in the
anomaly then disappears on both packet sequences before any limit is taken. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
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
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

theorem Compose.scalar_covariance (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : smearCovariant T M encode (fun _ : Unit => M.X) (fun _ i => i))
    (tag : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f) :
    formCovariant s T read (fun _ : Unit => M.X) (fun _ i => i) := by
  intro r _ u t x y hx hy e he hu ht fx fy
  let d : D := ⟪x,y⟫_ℂ • s.Ω
  have hΩ := spin_vacuum g T mul motion r
  have td : T r d = (d:H) := by
    change T r (⟪x,y⟫_ℂ • (s.Ω:H)) = ⟪x,y⟫_ℂ • (s.Ω:H)
    rw [map_smul,hΩ]
  have fd : s.P e d = (d:H) := by
    change s.P e (⟪x,y⟫_ℂ • (s.Ω:H)) = ⟪x,y⟫_ℂ • (s.Ω:H)
    rw [map_smul,s.fix he.le]
  have eq : ⟪x,y⟫_ℂ = ⟪s.Ω,d⟫_ℂ := by
    simp [d,inner_smul_right,inner_self_eq_norm_sq_to_K,s.unit]
  have ref := scalar_difference loc a he (G e he) (test e he) tag fx fy (s.fix he.le) fd eq
  have lhs := (fixed_test he (G e he) M.X hu ht).sub
    (fixed_test he (G e he) M.X (s.fix he.le) fd)
  have rhs := ((fixed_label (q:=q) loc (spinPacket r a) i he fx fy).sub
    (fixed_label (q:=q) loc (spinPacket r a) i he (s.fix he.le) fd)).const_mul M.cX
  rw [←(same e he).2]
  apply sub_left_inj.mp
  refine ref.trans (tendsto_nhds_unique (lhs.congr' ?_) rhs).symm
  filter_upwards with k
  have law := cov r () _ (a.valid hookTests k)
  simp only [tag,test,← law u t x y hx hy,← law s.Ω d s.Ω d hΩ td,spin_packet_probe]
  exact scalar_pair M encode v ⟨_,(spinPacket r a).valid hookTests k⟩ x y s.Ω d eq

#print axioms XuGap.Compose.scalar_covariance
end XuGap
