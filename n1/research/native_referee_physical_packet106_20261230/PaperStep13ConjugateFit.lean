import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Exact original simultaneous fit conjugation on the literal scalar
vector of Trajectory (4), before any actual array/field continuation. -/
noncomputable section
namespace Paper.Step13ConjugateFit
open Set
open scoped BigOperators
abbrev Trial (k : ℕ) := Fin (k+1)→ℂ

def phi {k:ℕ} (c:Trial k) (δ:ℂ) (Δ:Trial k→ℕ→ℂ) (b:Trial k):Trial k :=
  fun s=>c s+δ+∑ j∈Finset.range s.val,Δ b j

def box {k:ℕ} (c:Trial k) (r:Fin (k+1)→ℝ) : Set (Trial k) :=
  {b|∀ s,‖b s-c s‖≤r s}

def conjugate {k:ℕ} (b:Trial k):Trial k := fun s=>star (b s)

theorem conjugate_box {k:ℕ} (c b:Trial k) (r:Fin (k+1)→ℝ)
    (hc:conjugate c=c) (hb:b∈box c r):conjugate b∈box c r := by
  intro s
  have hcs:=congrFun hc s
  change star (c s)=c s at hcs
  change ‖star (b s)-c s‖≤r s
  rw [←hcs,←star_sub,norm_star]
  exact hb s

theorem conjugate_phi {k:ℕ} (c b:Trial k) (δ:ℂ) (Δ:Trial k→ℕ→ℂ)
    (hc:conjugate c=c) (hδ:star δ=δ)
    (hΔ:∀ b j,Δ (conjugate b) j=star (Δ b j)):
    phi c δ Δ (conjugate b)=conjugate (phi c δ Δ b) := by
  funext s
  have hcs:=congrFun hc s
  change star (c s)=c s at hcs
  simp [phi,conjugate,hΔ,star_add,star_sum,hcs,hδ]

theorem unique_fit_real {k:ℕ} (c b:Trial k) (r:Fin (k+1)→ℝ)
    (δ:ℂ) (Δ:Trial k→ℕ→ℂ) (hc:conjugate c=c) (hδ:star δ=δ)
    (hΔ:∀ b j,Δ (conjugate b) j=star (Δ b j))
    (hb:b∈box c r) (hf:phi c δ Δ b=b)
    (hu:∀ v,v∈box c r→phi c δ Δ v=v→v=b) : ∀ s,(b s).im=0 := by
  have he : phi c δ Δ (conjugate b)=conjugate b:=by
    rw [conjugate_phi c b δ Δ hc hδ hΔ,hf]
  have h:=hu (conjugate b) (conjugate_box c b r hc hb) he
  intro s
  have hs:=congrArg Complex.im (congrFun h s)
  change -(b s).im=(b s).im at hs
  linarith

/-- Real fitted levels remain positive in the actual uniform inner box
whenever the real center has the true positive margin of Trajectory. -/
theorem positive_fit_level {k:ℕ} (c b:Trial k) (r:Fin (k+1)→ℝ)
    (hb:b∈box c r) (s:Fin (k+1)) (hpos:r s<(c s).re) :
    0<(b s).re := by
  have hnorm:‖b s-c s‖≤r s:=hb s
  have hre:=Complex.abs_re_le_norm (b s-c s)
  rw [Complex.sub_re] at hre
  have h: -(r s)≤(b s).re-(c s).re:=(abs_le.mp (hre.trans hnorm)).1
  linarith

end Paper.Step13ConjugateFit

#print axioms Paper.Step13ConjugateFit.conjugate_box
#print axioms Paper.Step13ConjugateFit.conjugate_phi
#print axioms Paper.Step13ConjugateFit.unique_fit_real
#print axioms Paper.Step13ConjugateFit.positive_fit_level
