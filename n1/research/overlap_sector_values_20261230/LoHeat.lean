import LoGermClaim
import GoT.Proof.BorelCalculus
import GoT.Proof.VectorMeasure
import GoT.Proof.SymbolBound

/-!
# Positive-time operators are already determined by real translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.BorelCalculus
namespace LorentzGerm
variable {T : Theory}

def multiplier (t : ℝ) (p : E4) : ℂ := Real.exp (-t * max (p 0) 0)

theorem bounded {t : ℝ} (h : 0 ≤ t) : BddSymbol (multiplier t) := by
  refine ⟨by unfold multiplier;fun_prop,1,fun p => ?_⟩
  rw [multiplier,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_mul,neg_nonpos]
  exact mul_nonneg h (le_max_right _ _)

theorem on_cone (t : ℝ) {μ : Measure E4} (h : μ forwardConeᶜ = 0) :
    ∫ p, multiplier t p ∂μ = ∫ p, (Real.exp (-t * p 0) : ℂ) ∂μ := by
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ p ∂μ, p ∈ forwardCone from h] with p hp
  rw [multiplier,max_eq_left hp.1]

theorem heat : HeatClaim := by
  intro T s
  choose μ f k c using Proof.VectorMeasure Proof.SymbolBound T.H T.U s
  refine ⟨fun t => read f c (multiplier t),fun v => ⟨μ v,f v,k v,c v,?_⟩,?_⟩
  · intro t h
    exact (read_self f c (bounded h) v).trans (on_cone t (k v))
  · intro L l t h
    apply op_ext
    intro v
    obtain ⟨ν,i,_,u,g⟩ := l v
    have j := f v
    have eq : μ v = ν := measure_ext (fun x => (c v x).symm.trans (u x))
    exact (read_self f c (bounded h) v).trans ((on_cone t (k v)).trans
      (by rw [eq,g t h]))

#print axioms LorentzGerm.multiplier
#print axioms LorentzGerm.bounded
#print axioms LorentzGerm.on_cone
#print axioms LorentzGerm.heat
end LorentzGerm
