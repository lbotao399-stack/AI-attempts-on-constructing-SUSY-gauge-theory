import ChargeLimit.PacketSchwartz
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! Pass from convergence on decomposable tests to convergence on the
joint Schwartz space. The kernel takes values in the Banach space of
null sequences. No estimate for the joint test is assumed. -/
noncomputable section
open Paper MeasureTheory Filter Set SchwartzKernel
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ}

open scoped ZeroAtInfty

abbrev NullSeq := C₀(ℕ,ℂ)

def asNull (f : ℕ → ℂ) (h : Tendsto f atTop (𝓝 0)) : NullSeq :=
  ⟨⟨f,continuous_of_discreteTopology⟩,by rw [cocompact_eq_atTop]; exact h⟩

def coordinate (n : ℕ) : NullSeq →L[ℂ] ℂ where
  toFun f := f n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    rw [continuous_iff_continuousAt]
    exact fun f => (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (show Tendsto id (𝓝 f) (𝓝 f) from tendsto_id)).tendsto_at n

lemma null_vector {v : Test → NullSeq} (hv : ∀ n, IsForm fun f => v f n) : VectorForm v := by
  choose L hL using hv
  have h (n : ℕ) (f : Test) : L n f = v f n := congrFun (hL n) f
  have ht (f : Test) : Tendsto (fun n => L n f) atTop (𝓝 0) := by
    simpa only [h,cocompact_eq_atTop] using zero_at_infty (v f)
  letI : BaireSpace Test := test_baire
  have hb := PolynormableSpace.banach_steinhaus (𝓕:=L)
    (fun f => (ht f).isVonNBounded_range ℂ)
  refine ⟨{ toFun := v, map_add' := ?_, map_smul' := ?_, cont := ?_ },rfl⟩
  · intro f g
    exact ZeroAtInftyContinuousMap.ext fun n => by
      change v (f+g) n = v f n + v g n
      rw [← h,← h,← h,map_add]
  · intro c f
    exact ZeroAtInftyContinuousMap.ext fun n => by
      change v (c • f) n = c • v f n
      rw [← h,← h,map_smul]
  rw [continuous_iff_continuousAt]
  intro f
  change Tendsto v (𝓝 f) (𝓝 (v f))
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨U,hU,he'⟩ := Metric.equicontinuousAt_iff_pair.mp (hb.equicontinuous f) ε he
  filter_upwards [hU] with g hg n
  change dist (v f n) (v g n) < ε
  rw [← h,← h]
  exact he' f (mem_of_mem_nhds hU) g hg n

abbrev Joint (k : ℕ) := 𝓢(Points k,ℂ) →L[ℂ] ℂ

def Slotted (G : Joint k) := Ordered.Separate (fun f => G (packetTest f))

theorem packet_zero (G : ℕ → Joint k) (hs : ∀ n, Slotted (G n))
    (hg : ∀ f, Tendsto (fun n => G n (packetTest f)) atTop (𝓝 0))
    (φ : 𝓢(Points k,ℂ)) : Tendsto (fun n => G n φ) atTop (𝓝 0) := by
  let R (f : Fin k → Test) := asNull (fun n => G n (packetTest f)) (hg f)
  have hr : Ordered.Separate R := fun f i => null_vector (fun n => hs n f i)
  obtain ⟨C,m,hC,hm⟩ := hr.estimate
  obtain ⟨Ψ,hΨ⟩ := exists_kernel hr.multi C hC m hm
  have he (n : ℕ) : (coordinate n).comp Ψ = G n := by
    refine ContinuousLinearMap.ext_on (products_dense X k) ?_
    rintro P ⟨f,_,hP⟩
    change coordinate n (Ψ P) = _
    have hp : P = packetTest f := SchwartzMap.ext hP
    rw [hΨ f P hP,hp]
    rfl
  have ha : (fun n => G n φ) = ⇑(Ψ φ) := by
    funext n
    rw [← he]
    rfl
  rw [ha]
  simpa only [cocompact_eq_atTop] using zero_at_infty (Ψ φ)

end ChargeLimit.Heat
