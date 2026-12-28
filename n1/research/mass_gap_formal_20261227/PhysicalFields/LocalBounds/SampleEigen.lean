import LocalBounds.FieldPacket
import LocalBounds.DegreeLabel
/-! A boost eigenvector of the given representation gives exactly
the required weight of its sampled label. The same label is used at
every energy. No stress representation is needed in this argument. -/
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
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}

def Compose.slotEigen (A : SL2 →* (V ≃ₗ[ℂ] V)) (n : Spatial) (j : ℝ) (x : V) : Prop :=
  ∀ e ∈ Ioc (0:ℝ) 1, packetWeight j e • A (spinTranspose (spinBoost n e)) x = x

def Compose.pureSample (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (p : Bool) (b : V) : Prop :=
  ∀ f : hookTests.compact, M.smear (encode f) (!p) b = 0

theorem Compose.sample_band_law (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (cov : slotCovariant T M encode A)
    (law : slotEigen A n j x) (p : Bool) :
    bandLaw s T n j (F.point (label p x)).block := by
  intro e he u v r t hr ht f hf hu hv hr' ht'
  let b := spinBoost n e
  let a := Packet.standard
  have l := fixed_label (q:=q) loc a (label p x) hf hu hv
  have k := fixed_label (q:=q) loc (spinPacket b a) (label p x) hf hr' ht'
  refine tendsto_nhds_unique l ((k.const_mul (packetWeight j e)).congr' ?_)
  filter_upwards with i
  have c := cov b p x ⟨_,a.valid hookTests i⟩ u v r t hr ht
  change ⟪r,M.smear (encode (spinTestFunction b (a.probe hookTests i))) p x t⟫_ℂ = _ at c
  rw [spin_packet_probe] at c
  rw [(h p x).2,(h p x).2,c,← inner_smul_right,← LinearMap.smul_apply,← map_smul,law e he]

theorem Compose.sample_band_read (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (pure : pureSample M encode p x) (he : 0 < e) :
    readFromTests (samples_physical loc h) e x = (F.point (label p x)).block e := by
  refine tendsto_nhds_unique (sample_packet loc h he ?_)
    (packet_label (q:=q) loc Packet.standard he (label p x))
  intro f
  rw [(h p x).2,D1.tested]
  have a := pure f
  cases p <;> simp_all only [Bool.not_true,Bool.not_false,add_zero,zero_add]

theorem Compose.sample_spin_weight (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : slotCovariant T M encode A) (hn : ‖n‖ = 1)
    (law : slotEigen A n j x) (p : Bool) :
    spinWeight T n j (F.point (label p x)) :=
  degree_spin reg q T unit mul strong motion hn (sample_band_law loc h cov law p)

theorem Compose.slot_expansion (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : slotCovariant T M encode A) (hn : ‖n‖ = 1)
    (law : slotEigen A n j x) (pure : pureSample M encode false x) :
    pointExpansion T F n j (fun e => readFromTests (samples_physical loc h) e x) := by
  refine ⟨1,fun _ => label false x,fun _ => 1,fun _ => (h false x).1,?_,?_⟩
  · intro e he u v r t hr ht
    simp only [labelForm,Fin.sum_univ_one,one_mul]
    exact sample_spin_weight reg loc h T unit mul strong motion cov hn law false e he u v r t hr ht
  · intro e he
    simpa only [labelBlock,Fin.sum_univ_one,one_smul] using sample_band_read loc h pure he

#print axioms XuGap.Compose.sample_band_law
#print axioms XuGap.Compose.sample_band_read
#print axioms XuGap.Compose.sample_spin_weight
#print axioms XuGap.Compose.slot_expansion
end XuGap
