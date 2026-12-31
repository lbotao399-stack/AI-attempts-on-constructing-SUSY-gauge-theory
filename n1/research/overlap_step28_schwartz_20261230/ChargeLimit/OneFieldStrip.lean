import ChargeLimit.OneFieldLine
import ChargeLimit.Distant

/-! Two future lines propagate a zero in a distant strip to the origin. This version asks for no spectral information about the bra. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

theorem Forward.strip {v : T.H} (h : Forward W v) (u : T.H) {R : ℝ}
    (hs : ∀ s : ℝ, R < s → ∀ t : ℝ, |t| < 1 →
      coefficient (T:=T) u v (point (s • right) + atTime t) = 0) :
    ⟪u,v⟫_ℂ = 0 := by
  have h₁ (s : ℝ) (hr : R < s) :
      coefficient (T:=T) u v ((0:X) + s • ray) = 0 := by
    apply h.zero u e_future _ (x:=-s)
    have ht : ∀ᶠ t in 𝓝 (-s), |s+t| < 1 :=
      (continuous_const.add continuous_id).abs.continuousAt.eventually
        (gt_mem_nhds (by simp : |s + -s| < 1))
    refine ht.mono fun t ht => ?_
    have he : (0:X) + s • ray + t • e = point (s • right) + atTime (s+t) := by
      rw [zero_add,ray,smul_add,add_assoc,← add_smul,location]; rfl
    rw [he]
    exact hs s hr _ ht
  have h₂ := h.zero u ray_future 0 (x:=R+1)
    ((lt_mem_nhds (show R < R+1 by linarith)).mono h₁)
  rw [Spectrum.coefficient,W.poincare_one] at h₂
  exact h₂

variable {A : Op T} {p : Bool} {r : ℝ}

lemma Forward.local_zero (h : LocalAt T 0 r p A) (hz : A (vacuum (kinBase W)) = 0)
    {b : Word} (hb : CompactWord b)
    (hs : Forward W (vec (kinBase W) b)) : A (vec (kinBase W) b) = 0 := by
  let V := kinBase W
  obtain ⟨C,hC⟩ := h.adjoint V
  obtain ⟨R,hR⟩ := h.strip_zero V hz b hb
  apply Subtype.ext
  rw [Submodule.coe_zero]
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [← hC]
  apply hs.strip _ (R:=R)
  intro s hr t ht
  change ⟪(C (A (vec V b)):T.H),
    (act V (point (s • right) + atTime t) 1 (vec V b):T.H)⟫_ℂ = 0
  rw [hC,hR s hr t ht,Submodule.coe_zero,inner_zero_right]

end ChargeLimit.OneField
