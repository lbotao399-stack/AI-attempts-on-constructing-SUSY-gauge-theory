import LocalBounds.SlotDetect
/-! Restrict the abstract test type to the actual compact probes and
quotient the fields by their common kernel. Supercharges and spacetime
derivatives respect this kernel by the multiplet identities. -/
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

def Compose.compactProbe (f : Hook.S) : hookTests.compact := by
  classical
  exact if h : f ∈ hookTests.compact then ⟨f,h⟩ else 0

theorem Compose.compact_probe_eq (f : hookTests.compact) : compactProbe f = f := by
  unfold compactProbe
  rw [dif_pos f.property]

def Compose.compactMultiplet (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) :
    PointMultiplet q.physical (V ⧸ compactKernel M encode) hookTests.compact where
  fz f := M.fz (encode f)
  cX := M.cX
  common f := M.common _
  smear f p := (compactKernel M encode).liftQ (M.smear (encode f) p) (fun _ hb => hb f p)
  detects := by
    intro u v
    obtain ⟨a,rfl⟩ := (compactKernel M encode).mkQ_surjective u
    obtain ⟨b,rfl⟩ := (compactKernel M encode).mkQ_surjective v
    exact fun h => (Submodule.Quotient.eq _).mpr ((compact_iff M encode a b).mpr h)
  Q i := (compactKernel M encode).mapQ _ (M.Q i) (by
    intro b hb f p
    rw [M.hQ,hb f (!p),map_zero])
  bar j := (compactKernel M encode).mapQ _ (M.bar j) (by
    intro b hb f p
    rw [M.hbar,hb f (!p),map_zero])
  deriv i j := (compactKernel M encode).mapQ _ (M.deriv i j) (by
    intro b hb f p
    rw [M.hd,hb f p,map_zero])
  hQ := by
    intro f p i u
    obtain ⟨b,rfl⟩ := (compactKernel M encode).mkQ_surjective u
    exact M.hQ (encode f) p i b
  hbar := by
    intro f p j u
    obtain ⟨b,rfl⟩ := (compactKernel M encode).mkQ_surjective u
    exact M.hbar (encode f) p j b
  hd := by
    intro f p i j u
    obtain ⟨b,rfl⟩ := (compactKernel M encode).mkQ_surjective u
    exact M.hd (encode f) p i j b
  J i j := (compactKernel M encode).mkQ (M.J i j)
  X := (compactKernel M encode).mkQ M.X
  Xstar := (compactKernel M encode).mkQ M.Xstar
  Bstar := (compactKernel M encode).mkQ M.Bstar
  hJ f p i j := M.hJ (encode f) p i j
  hX f p := M.hX (encode f) p
  hStar f p := M.hStar (encode f) p
  hEven f := M.hEven (encode f)
  curl f := M.curl (encode f)

theorem Compose.compact_apply (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (f : hookTests.compact) (p : Bool) (b : V) :
    (compactMultiplet M encode).smear f p ((compactKernel M encode).mkQ b) =
      M.smear (encode f) p b := rfl

theorem Compose.compact_separates (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) :
    compactKernel (compactMultiplet M encode) compactProbe = ⊥ := by
  apply eq_bot_iff.mpr
  intro b hb
  apply (compactMultiplet M encode).detects
  intro f p
  rw [map_zero]
  simpa only [compact_probe_eq] using hb f p

#print axioms XuGap.Compose.compact_probe_eq
#print axioms XuGap.Compose.compact_apply
#print axioms XuGap.Compose.compact_separates
end XuGap
