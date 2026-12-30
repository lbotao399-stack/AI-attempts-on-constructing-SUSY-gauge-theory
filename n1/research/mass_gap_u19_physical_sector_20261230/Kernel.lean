import PhysicalSector.Average
import Recon.Proof.TubeFunction
import SchwartzKernel.Leaves

/-! Keep the universal kernel in Recon.tubeCore_of_nodes before integrating
it against the Euclidean profile. No pointwise sector limit is assumed. -/
noncomputable section
open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors Recon
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

theorem kernel (n : ℕ) :
    ∃ R : (Fin (n+1) → Fin 4 → ℂ) → 𝓢(Fin (n+1) → E4, ℂ),
    ∀ T : Theory, Core T → ∀ (V : Fin (n+1) → T.L) (Φ : 𝓢(Fin (n+1) → E4, ℂ) →L[ℂ] T.H),
    IsSmearing T V Φ → Continues T V fun z => ⟪(T.Ω : T.H), Φ (R z)⟫_ℂ := by
  have hP := productFunction
  have hX := exchange_of familyIntegral shiftFamily
  have hK := kernels_of_nodes (expFamily_of expFactor) cutoff coneDecay transform attach
  have hS := commonShift
  have hN := insertion_of productFunction attach shiftFamily
  have hL := chainLimit_of damping
  obtain ⟨β, β1, κ, hκ, ρ, ρ1, hR⟩ := hK
  obtain ⟨R, _, dR, bR⟩ := hR n
  refine ⟨R, fun T hT V Φ hΦ => ?_⟩
  let w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ (T.Ω : T.H)).comp Φ
  have hw (P) : w P = ⟪(T.Ω : T.H), Φ P⟫_ℂ := rfl
  refine ⟨dR w, fun h hh => ?_⟩
  obtain ⟨P, hPx⟩ := hP (n + 1) h
  have key (ε : ℝ) (ε0 : 0 < ε) : ∫ x : Fin (n + 1) → E4, w (R (bd x ε)) * ∏ j, h j (x j) =
      ⟪(T.Ω : T.H), (chain T n V h fun _ => κ ε : T.H)⟫_ℂ := by
    have a (x : Fin (n + 1) → E4) : w (R (bd x ε)) * ∏ j, h j (x j) = P x * w (tr x (R (bd 0 ε))) := by
      rw [boundary_shift bR ε0 x, hw, hS T hT V Φ hΦ, ← hw, hPx, mul_comm]
    simp only [a]
    rw [hX (n + 1) w P (R (bd 0 ε)), ← hN T hT n V h (fun _ => κ ε) ρ ρ1]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    have e := hΦ (fun j => SchwartzMap.compSubConstCLM ℂ (a j) (h j)) (tr a P) fun x => by
      simp only [SchwartzMap.compSubConstCLM_apply, hPx, Pi.sub_apply]
    have b := bR ε ε0 0 a
    change R (bd 0 ε) a = _ at b
    simp only [hw, e, b, Pi.zero_apply, sub_zero]
  have lim := (hL T hT β κ β1 hκ n V h 0)
  simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at lim
  refine (((innerSL ℂ (T.Ω : T.H)).continuous.tendsto _).comp lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε ε0
  exact (key ε ε0).symm

variable {T : Theory} {D : Decomposition T} {n : ℕ}

theorem point_average (h : Operators T) (hd : Decomposes D)
    (V : Fin (n+1) → T.L)
    {W : (Fin (n+1) → Fin 4 → ℂ) → ℂ} (hw : Continues T V W)
    {G : D.Λ → (Fin (n+1) → Fin 4 → ℂ) → ℂ}
    (hg : ∀ᵐ a ∂D.μ, Continues (D.F a).theory V (G a))
    {z : Fin (n+1) → Fin 4 → ℂ} (hz : z ∈ tube (n+1)) :
    Integrable (fun a => G a z) D.μ ∧ (∫ a, G a z ∂D.μ) = W z := by
  classical
  obtain ⟨R, eq⟩ := kernel n
  obtain ⟨Φ, hΦ⟩ := SchwartzKernel.jointSmearing T h.fields _ V
  have ex (a : D.Λ) : ∃ A : 𝓢(Fin (n+1) → E4, ℂ) →L[ℂ] (D.F a).H,
      Operators (D.F a).theory → IsSmearing (D.F a).theory V A := by
    by_cases k : Operators (D.F a).theory
    · obtain ⟨A, ha⟩ := SchwartzKernel.jointSmearing (D.F a).theory k.fields _ V
      exact ⟨A, fun _ => ha⟩
    · exact ⟨0, fun k' => (k k').elim⟩
  choose A ha using ex
  have e : (fun a => G a z) =ᵐ[D.μ] fun a => ⟪((D.F a).Ω : (D.F a).H), A a (R z)⟫_ℂ := by
    filter_upwards [hd.operators, hg] with a op c
    exact continues_unique c (eq _ (Core.of_fields op.fields op.relativity.spectrum)
      V (A a) (ha a op)) hz
  have u := continues_unique hw (eq T (Core.of_fields h.fields h.relativity.spectrum) V Φ hΦ) hz
  obtain ⟨i, av⟩ := averaged SchwartzKernel.productsDense h hd V Φ hΦ A ha (R z)
  exact ⟨i.congr e.symm, (integral_congr_ae e).trans (av.trans u.symm)⟩

#print axioms PhysicalSector.kernel
#print axioms PhysicalSector.point_average
end PhysicalSector
