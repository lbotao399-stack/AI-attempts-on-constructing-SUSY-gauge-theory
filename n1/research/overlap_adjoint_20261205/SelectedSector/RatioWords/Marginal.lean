import RatioWords.Mayer

/-! All endpoint marginals inherit the same ceiling. Their inverses are taken after restricting the covariance. -/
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
open ActualPrincipalGramSpectral851 (actualWindow)
open MeasureTheory
open scoped ENNReal

theorem loosen {Y : Type} [DecidableEq Y] {C : Matrix Y Y ℝ}
    (h : (P • (1 : Matrix Y Y ℝ) - C).PosSemidef) (le : P ≤ Q) :
    (Q • (1 : Matrix Y Y ℝ) - C).PosSemidef := by
  have v := h.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr le))
  rw [sub_smul] at v
  convert v using 1
  abel

def Marginal (A : Matrix G G ℝ) (O : NativeWindowRoster G) (M K : ℝ) : Prop :=
  0 < K ∧ ∀ {I : Type} [DecidableEq I] (loc : I ↪ G),
    let C := actualWindow (actualSymCovariance A O) loc
    C.PosDef ∧ (C - (1/(2*M):ℝ) • (1 : Matrix I I ℝ)).PosSemidef ∧
      (K • (1 : Matrix I I ℝ) - C).PosSemidef

theorem marginal (p : Family 0 u t D d ρ μ M M U E) (z : Locality O d ρ μ M M σ r Q)
    (ok : discrepancy σ r M (mass ρ μ M M Q) ≤ 1/(2*M)) :
    Marginal (U u) O M (mass ρ μ M M Q + 1/(2*M)) := by
  have hm := p.spec.gap.trans p.spec.high
  have hb : 0 ≤ mass ρ μ M M Q := (WindowJets.window_prices p O z).1.cost
  refine ⟨by positivity,?_⟩
  intro I _ loc
  have v := p.restrict O z loc ok
  exact ⟨v.1,v.2.1,loosen v.2.2 (add_le_add le_rfl ok)⟩

def Joint (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ)
    (β : ℂ) (g : ℝ) (loc : I ↪ G) {Γ : Type} [Fintype Γ] [Fintype I] [DecidableEq I]
    (lab : Γ ↪ RatioLabel G I) (K : ℝ) : Prop :=
  let C := actualWindow (actualSymCovariance A O) loc
  let f := fun z => ∏ γ, selectedRatioMayer A O j β g loc lab γ z
  let ν := originalGaussianMeasure944 C⁻¹
  Small A O j β g loc lab K ∧ MemLp f 4 ν ∧
    eLpNorm f 4 ν ≤ ENNReal.ofReal (∏ γ, Real.exp (2+8*K) * ratioPrice A O j β g loc (lab γ))

theorem joint_of_small [Fintype I] [DecidableEq I] [Fintype Γ] (lab : Γ ↪ RatioLabel G I)
    (c : Marginal A O M K) (h : Small A O j β g loc lab K) : Joint A O j β g loc lab K := by
  obtain ⟨p,_,v⟩ := c.2 loc
  have b := fourth_bound lab c.1 p v h
  exact ⟨h,⟨(continuous_finsetProd _ (fun γ _ => continuous lab γ)).aestronglyMeasurable,
    b.trans_lt ENNReal.ofReal_lt_top⟩,b⟩

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.loosen
#print axioms XuGap.RatioWords.Marginal
#print axioms XuGap.RatioWords.marginal
#print axioms XuGap.RatioWords.Joint
#print axioms XuGap.RatioWords.joint_of_small
