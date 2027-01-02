import RatioWords.Residual

/-! The numerical coupling tests replace both the per-coordinate and per-label inputs. Only the full-space displacement sum enters the tests. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
open WindowJets (Control Locality Family cost mass discrepancy)
open ActualSelectedWindowMean851 (actualFullMean)
variable [Fintype G]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X}
  {N : ℕ} {D ρ μ M B T r S : ℝ} {U : X → Matrix G G ℝ} {j : G → ℝ}
variable [DecidableEq G] {O : NativeWindowRoster G}
  {β : ℂ} {g : ℝ} {loc : I ↪ G}
variable [Fintype I] [DecidableEq I] [Fintype Γ] (lab : Γ ↪ RatioLabel G I)

def total (β : ℂ) (g S M B L : ℝ) :=
  Real.sqrt (‖-β*(g:ℂ)‖*L) +
    2 * Real.sqrt ‖β*(g:ℂ)^2/2‖ *
      (Real.sqrt B * S / (1 - Real.sqrt B * S) * (Real.sqrt M * S))

def Reserve (β : ℂ) (g S M B L K : ℝ) : Prop :=
  Real.sqrt B * S < 1 ∧ total β g S M B L ≤ 1 ∧ 16 * total β g S M B L ≤ 1/(2*K)

def Small (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ)
    (β : ℂ) (g : ℝ) (loc : I ↪ G) (lab : Γ ↪ RatioLabel G I) (K : ℝ) : Prop :=
  (∀ γ, ratioPrice A O j β g loc (lab γ) ≤ 1) ∧
    ∀ i, 16 * selectedRatioRho A O j β g loc lab i ≤ 1/(2*K)

theorem rho (geo : Geometry d) (hS : 0 ≤ S)
    (shell : ∀ i, (∑ j, Real.exp (-(σ/2)*d i j)) ≤ S)
    (v : Entries A O j d σ M B L) (β : ℂ) (g : ℝ) (loc : I ↪ G)
    (contraction : Real.sqrt B * S < 1) (i : I) :
    selectedRatioRho A O j β g loc lab i ≤ total β g S M B L :=
  charge geo le_rfl (shells geo hS shell M) (shells geo hS shell B)
    loc (ratioPrice A O j β g loc) (fun _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (linear v β g loc) (quadratic v β g loc) lab contraction i

theorem small (geo : Geometry d) (hS : 0 ≤ S)
    (shell : ∀ i, (∑ j, Real.exp (-(σ/2)*d i j)) ≤ S)
    (v : Entries A O j d σ M B L) (res : Reserve β g S M B L K) :
    Small A O j β g loc lab K := by
  have hv := rho lab geo hS shell v β g loc res.1
  exact ⟨fun γ => (individual (ratioPrice A O j β g loc) (fun _ => Real.sqrt_nonneg _) lab hv γ).trans res.2.1,
    fun i => (mul_le_mul_of_nonneg_left (hv i) (by norm_num : (0:ℝ) ≤ 16)).trans res.2.2⟩

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.total
#print axioms XuGap.RatioWords.Reserve
#print axioms XuGap.RatioWords.Small
#print axioms XuGap.RatioWords.rho
#print axioms XuGap.RatioWords.small
