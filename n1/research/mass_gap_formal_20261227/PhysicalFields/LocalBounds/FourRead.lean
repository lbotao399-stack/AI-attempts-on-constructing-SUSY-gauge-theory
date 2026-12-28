import LocalBounds.OrderedRead

/-!
The four ordered words bs, sb, ea and ae entering the strict
estimate are all read on the one timelike spectral projection.
The coefficient v is the one used in the original centring.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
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


include unit mul strong motion in
theorem Compose.four_read (loc : F.Local g q.positive t)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L) (hρ : 0 < ρ)
    (ℓ : Fin 4 → Λ) {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    (hx : siteComponents F ℓ v x) (ps : F.parity (ℓ 3) = F.parity (ℓ 0))
    (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : ∀ i : Fin 8, i.val < 4 → ∀ r : ℝ, 1 ≤ r →
      wordBoost T (rayAxis p.spinor) 2 (siteWord v x x i r)) (r : ℝ) (hr : 1 ≤ r) :
    let Y := testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x x))
    let G := both (physicalProj m Spectral.timelike) (s.Ω:H) (Timelike.EvenRead SU2 2)
    G (Y.bs r) ∧ G (Y.sb r) ∧ G (Y.ea r) ∧ G (Y.ae r) := by
  have h (i : Fin 8) (hi : i.val < 4)
      (hp : F.parity (ℓ (siteTag i false)) = F.parity (ℓ (siteTag i true))) :
      both (physicalProj m Spectral.timelike) s.Ω (Timelike.EvenRead SU2 2)
        (fun u => operatorTest m (u/r) (inverseAt hv p ρ (u/r))
          (wordValue s (siteWord v x x i r) (u/r))) := by
    have k := wt i hi r hr
    rw [site_ordered q ℓ (p:=p) hx] at k ⊢
    exact ordered_read q T unit mul strong motion loc turn var law hv p hρ hr _ _ hp k
  exact ⟨h 0 (by decide) ps,h 1 (by decide) ps.symm,
    h 2 (by decide) pa,h 3 (by decide) pa.symm⟩

#print axioms XuGap.Compose.four_read
end XuGap
