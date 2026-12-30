import XuGap.SharpLowGram
import XuGap.SharpLowVary
import XuGap.SharpLowSymbols

/-!
# The whole Gram, the spectral filter and the output solve on one space
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {Ω E Y ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    {B : Ω → E →ₗ[ℂ] Y}

theorem Borel.normal (hb : Borel B) : Borel (fun ω => normalized (B ω)) := by
  let b := fun ω => gramBasis (B ω)
  let e := fun ω => gramEnergy (B ω)
  have h := Borel.spectral (f := fun t => (Real.sqrt t)⁻¹) b e (fun ω => gram_symmetric (B ω))
    (fun ω i => gram_column (B ω) i) reciprocal_closed (hb.comp hb.adj)
  exact h.comp hb

theorem Borel.initial (hb : Borel B) : Borel (fun ω => SharpLow.initial (normalized (B ω))) :=
  (hb.normal.adj).comp hb.normal

variable (b : Ω → OrthonormalBasis ι ℂ E) (e : Ω → ι → ℝ)
    {A : Ω → E →ₗ[ℂ] E} (ha : ∀ ω, (A ω).IsSymmetric)
    (he : ∀ ω i, A ω (b ω i) = (e ω i : ℂ) • b ω i)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (q : ℝ)

include ha he in
theorem Borel.full (hb : Borel B) (hm : Borel A) : Borel (fun ω =>
    SharpLow.recover hc hc' (SharpLow.initial (normalized (B ω))) (multiplier (b ω) (e ω) (ramp q))) :=
  hb.initial.recover hc hc' (Borel.spectral b e ha he (ramp_closed q) hm)

#print axioms XuGap.SharpLow.Borel.normal
#print axioms XuGap.SharpLow.Borel.initial
#print axioms XuGap.SharpLow.Borel.full

end XuGap.SharpLow
