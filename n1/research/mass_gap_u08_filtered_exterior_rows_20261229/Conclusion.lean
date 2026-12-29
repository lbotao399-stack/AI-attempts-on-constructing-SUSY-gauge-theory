import ExteriorRead.Rate
import ExteriorRead.Fibre
import ExteriorRead.Contacts
import ExteriorRead.Cells
import ExteriorRead.Remainder

/-! Joint estimate with the physical normalizations and the
comparison errors kept separate. All scalar residuals are explicit. -/

namespace ExteriorRead
open MeasureTheory

/-- X and Y are bounds for the original absolute integrals after
grouping into joint cells. The comparison is made on the same draw.
In applications p can be any prescribed positive power of x_N. -/
theorem original_prices {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y n o : Ω → ℝ} {a ρ R β d M C t A B u p e X Y : ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ) (hn : Integrable n μ) (ho : Integrable o μ)
    (ha : 0 < a) (hρ : 0 < ρ) (hr : ρ ≤ 1) (hb : 1 ≤ β)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (ht : 0 ≤ t) (hs : t^2 = R^2*(2*d*β/a))
    (hM : 2*(C+1) ≤ M) (hM' : 0 ≤ M) (hu : (∫ w, n w ∂μ) ≤ M)
    (W : Response β ρ C (∫ w, o w ∂μ))
    (hw : ∀ᵐ w ∂μ, Nonempty (OnDraw (a*ρ) d R (n w) (o w) (x w) (y w)))
    (hA : 0 ≤ A) (hL : R^2 ≤ A*a*u) (hB : u*β ≤ B)
    (hp : 0 ≤ p) (he : e ≤ p/2)
    (h₁ : M^2*(2*d)*(A*B) ≤ (p/2)^2) (h₂ : (3*d+1)*M*(A*B) ≤ p/2)
    (hX : X ≤ (∫ w, x w ∂μ)+e) (hY : Y ≤ (∫ w, y w ∂μ)+e) :
    X ≤ p ∧ Y ≤ p := by
  obtain ⟨h, k⟩ := filtered_prices hx hy hn ho ha hρ hr hb hd hR ht hs hM hu W hw
  have hh := wave_price ha (le_trans zero_le_one hb) hA hL hB
  exact ⟨tiny_transfer hX (wave_single hd (by positivity : 0 ≤ p/2) h hs hh h₁) he,
    tiny_transfer hY (wave_double hM' hd k hh h₂) he⟩

end ExteriorRead

#print axioms ExteriorRead.original_prices
