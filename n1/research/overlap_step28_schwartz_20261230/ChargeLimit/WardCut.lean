import ChargeLimit.WardSlot
import ChargeLimit.WardSignal

/-! Factor out the common spectator phase and annihilate
the entire cut divergence before taking any limit. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}
open GNS
open Physical (Word vec product product_append)
variable {l : Fin k → Paper.Field} {u : Fin k → Test} {q : 𝓢(Points k,ℂ)}

def rest (l : Fin k → Paper.Field) (j : Fin k) :=
  ∏ i ∈ Finset.univ.erase j, timeFactor (l i)

lemma phase_update (l : Fin k → Paper.Field) (j : Fin k) (b : Paper.Field) :
    factor (Function.update l j b) = timeFactor b * rest l j := by
  rw [factor,← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  apply congrArg (timeFactor b * ·)
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma phase_weight (z y : ℂ) (α μ : Fin 4) (l : Fin k → Paper.Field) (j : Fin k)
    (b : Paper.Field) :
    euclideanRows z y μ α b * factor (Function.update l j b) =
      rest l j * mark z y μ α b := by
  rw [phase_update,← mark_eq]
  ring

lemma wave_zero (n : ℕ) (hf : HasCompactSupport (⇑f)) : wave 0 n hf = waveTest n hf := by
  have he : advance (-0) f = f := by
    ext x
    have ht : Tubes.tick (-0) = 0 := by
      ext i
      by_cases h : i = 3 <;> simp [Tubes.tick,h]
    rw [advance_apply,ht,sub_zero]
  have hw {g : Test} (hg : HasCompactSupport (⇑g)) (h : g = f) :
      waveTest n hg = waveTest n hf := by
    subst g
    rfl
  exact hw _ he

lemma cut_insert (W : IsWightman T) (hc : conserved T z y) (α : Fin 4)
    (hf : HasCompactSupport (⇑f)) (p r : Word) (n : ℕ) :
    (∑ μ, ∑ b, mark z y μ α b * vacuumNumber (kin W)
      (p ++ (b,waveTest n (partial_compact hf μ))::r)) = 0 := by
  have he : carrier T z y α (wave 0 n hf) = 0 := by
    rw [carrier,show divCurrent T z y α (wave 0 n hf) = 0 from hc _ _ _ (partial_eq _),smul_zero]
  have hv := congrArg (fun A : Physical.Op T =>
    ⟪T.vacuum,(Physical.product T p (A (vec (kin W) r)):T.H)⟫_ℂ) he
  rw [carrier_expand W] at hv
  simp only [wave_zero,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,LinearMap.zero_apply,
    map_zero,Submodule.coe_zero,inner_zero_right,vec] at hv
  simpa only [vacuumNumber,vec,product_append,Physical.product,Module.End.mul_apply] using hv

lemma cut_sum (W : IsWightman T) (hc : conserved T z y) (α : Fin 4)
    (l : Fin k → Paper.Field) (j : Fin k) (hu : ∀ i, HasCompactSupport (⇑(u i))) (n : ℕ) :
    (∑ μ, ∑ b, euclideanRows z y μ α b * factor (Function.update l j b) *
      vacuumNumber (kin W) (cutWord (Function.update l j b) (varied_compact hu j μ) n)) = 0 := by
  obtain ⟨p,r,he⟩ := split_cut l hu j n
  simp only [he,phase_weight,mul_assoc,← Finset.mul_sum]
  rw [cut_insert W hc α (hu j) p r n,mul_zero]

end ChargeLimit.LatticeWard
