import LocalBounds.ScaledPairs
import LocalBounds.SixBounds

/-!
# Uniform estimates on the six actual orderings

Only the four centered one-point matrices of the same label list
enter the power hypotheses. The odd and even constants below are
independent of the transfer width and of both length parameters.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c d : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ}

open UniformGradient Displace.Terms
variable {r : ℝ}




def Compose.sitePowers (F : PointFamily m Λ) (ℓ : Fin 4 → Λ) : Prop :=
  singlePower (F.point (ℓ 0)) 2 ∧
  singlePower (F.point (ℓ 1)) (5/2) ∧
  singlePower (F.point (ℓ 2)) (5/2) ∧
  singlePower (F.point (ℓ 3)) 3

variable {ℓ : Fin 4 → Λ} {p : Probe L} {x : ℕ → ℝ → physicalSite q p.spinor p.w}

def Compose.siteTested (hv : v ≠ 0) (p : Probe L) (x : ℕ → ℝ → physicalSite q p.spinor p.w)
    (i : Fin 8) (r u ρ : ℝ) :=
  operatorTest m (u/r) (inverseAt hv p ρ (u/r)) (wordValue s (siteWord v x x i r) (u/r))

theorem Compose.site_tested (hv : v ≠ 0) (hx : siteComponents F ℓ v x)
    (i : Fin 8) (r u ρ : ℝ) :
    siteTested q hv p x i r u ρ = operatorTest m (u/r) (inverseAt hv p ρ (u/r))
      (wordValue s (orderedWord g q.positive F (ℓ (siteTag i false))
        (ℓ (siteTag i true)) p.w r) (u/r)) := by
  rw [siteTested,site_ordered q ℓ (p:=p) hx]

include unit mul strong motion in
theorem Compose.six_from_singles (loc : F.Local g q.positive t)
    (var : rawVariations F q) (law : dottedLaw q T)
    (hv : v ≠ 0) (p : Probe L) {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    (hx : siteComponents F ℓ v x) (pw : sitePowers F ℓ)
    (hb : F.parity (ℓ 3) = false) (hs : F.parity (ℓ 0) = false)
    (ha : F.parity (ℓ 1) = true) (he : F.parity (ℓ 2) = true)
    (wt : siteWeights T F p ℓ) : sixBounds hv p x := by
  obtain ⟨s₁,a₁,e₁,b₁⟩ := pw
  obtain ⟨s₂,a₂,e₂,b₂⟩ := wt
  obtain ⟨K0,k0,h0⟩ := paired_even q T unit mul strong motion loc var law hv p
    b₁ s₁ b₂ s₂ (by rw [hb,hs];rfl) (by norm_num) (by norm_num)
  obtain ⟨K1,k1,h1⟩ := paired_even q T unit mul strong motion loc var law hv p
    s₁ b₁ s₂ b₂ (by rw [hs,hb];rfl) (by norm_num) (by norm_num)
  obtain ⟨K2,k2,h2⟩ := paired_even q T unit mul strong motion loc var law hv p
    e₁ a₁ e₂ a₂ (by rw [he,ha];rfl) (by norm_num) (by norm_num)
  obtain ⟨K3,k3,h3⟩ := paired_even q T unit mul strong motion loc var law hv p
    a₁ e₁ a₂ e₂ (by rw [ha,he];rfl) (by norm_num) (by norm_num)
  obtain ⟨K4,k4,h4⟩ := paired_odd q T unit mul strong motion loc hv p
    a₁ s₁ a₂ s₂ (by rw [ha,hs];rfl) (by norm_num) (by norm_num)
  obtain ⟨K5,k5,h5⟩ := paired_odd q T unit mul strong motion loc hv p
    s₁ a₁ s₂ a₂ (by rw [hs,ha];rfl) (by norm_num) (by norm_num)
  let A := 2*(K0+K1+K2+K3+K4+K5)
  have hA : K0 ≤ A/2 ∧ K1 ≤ A/2 ∧ K2 ≤ A/2 ∧ K3 ≤ A/2 ∧ K4 ≤ A/2 ∧ K5 ≤ A/2 := by
    unfold A
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨l0,l1,l2,l3,l4,l5⟩ := hA
  refine ⟨A,fun ρ hρ => ⟨?_,?_⟩⟩
  · intro r u hr hu
    have ur := hu.1
    have rr := zero_lt_one.trans_le hr
    have eq : r^2*Real.sqrt r*(r^2*Real.sqrt r) = r^5 := by
      calc
        _ = r^4*(Real.sqrt r)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt rr.le];ring
    change ‖(r^3*r^2) • siteTested q hv p x 0 r u ρ‖ ≤ A/2*u^3*Real.sqrt ρ ∧
      ‖(r^2*r^3) • siteTested q hv p x 1 r u ρ‖ ≤ A/2*u^3*Real.sqrt ρ ∧
      ‖(r^2*Real.sqrt r*(r^2*Real.sqrt r)) • siteTested q hv p x 2 r u ρ‖ ≤ A/2*u^3*Real.sqrt ρ ∧
      ‖(r^2*Real.sqrt r*(r^2*Real.sqrt r)) • siteTested q hv p x 3 r u ρ‖ ≤ A/2*u^3*Real.sqrt ρ
    rw [show r^3*r^2=r^5 by ring,show r^2*r^3=r^5 by ring,eq]
    simp only [site_tested q hv hx]
    exact ⟨(h0 ρ hρ.1 r u hr hu).trans (by gcongr),
      (h1 ρ hρ.1 r u hr hu).trans (by gcongr),
      (h2 ρ hρ.1 r u hr hu).trans (by gcongr),
      (h3 ρ hρ.1 r u hr hu).trans (by gcongr)⟩
  · intro r u hr hu
    have ur := hu.1
    have rp := hρ.1
    change ‖(r^2*Real.sqrt r*r^2) • siteTested q hv p x 4 r u ρ‖ ≤
        A/2*(u^2*Real.sqrt u)*(ρ*Real.sqrt ρ) ∧
      ‖(r^2*(r^2*Real.sqrt r)) • siteTested q hv p x 5 r u ρ‖ ≤
        A/2*(u^2*Real.sqrt u)*(ρ*Real.sqrt ρ)
    rw [mul_comm (r^2) (r^2*Real.sqrt r)]
    simp only [site_tested q hv hx]
    exact ⟨(h4 ρ hρ.1 r u hr hu).trans (by gcongr),(h5 ρ hρ.1 r u hr hu).trans (by gcongr)⟩

#print axioms XuGap.Compose.site_tested
#print axioms XuGap.Compose.six_from_singles
end XuGap
