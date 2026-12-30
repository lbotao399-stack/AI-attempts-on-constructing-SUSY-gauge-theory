import StripBound.BoxCost
import LatticeDag.Chessboard
import MassLift.Factors

/-! Fixed-period readings and the price of a derivative bound. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
def value (D : Notes tr) (i : ℕ) (𝒰 : Ultrafilter ℕ) (w : Word) :=
  limUnder (𝒰 : Filter ℕ) fun N => wordVal D.R D.z i N w

def sizeAt (D : Notes tr) (i : ℕ) (𝒰 : Ultrafilter ℕ) (w : Word) :=
  ‖value D i 𝒰 w‖

def Settled (D : Notes tr) (A : Finset Label) (i : ℕ) (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∀ {w}, Safe A (tr.side i) δ w →
    Tendsto (fun N => wordVal D.R D.z i N w) 𝒰 (𝓝 (value D i 𝒰 w))

theorem Safe.margin {e : ℝ} (s : Safe A d δ w) (g : e ≤ δ) : Safe A d e w :=
  ⟨s.labels,s.sep.imp fun {_ _} hpq x hx y hy => g.trans (hpq x hx y hy),
    fun ν => (s.inside ν).widen (by linarith) (by linarith)⟩

theorem large_budget {c : ℝ} (hC : |c| ≤ C) (hB : 0 ≤ B) (hd : 0 < δ)
    (K : ℕ) (b : BoundedTests r B w) :
    Real.exp (c*d^4) * (w.map (MassLift.term c δ K r)).prod ≤
      Real.exp (C*d^4) * (C / δ^K * B) ^ w.length := by
  have hc : 0 ≤ C / δ^K := div_nonneg ((abs_nonneg _).trans hC) (by positivity)
  have e : (w.map (MassLift.term c δ K r)).prod ≤ (C / δ^K * B)^w.length := by
    refine (MassLift.term_prod hd hC le_rfl K w).trans ?_
    have g (p : Mark) (hp : p ∈ w) : MassLift.gauge r p.2 ≤ B :=
      Seminorm.finset_sup_apply_le hB fun j hj => b p hp j
        (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
    have z := MassLift.weights_mono (MassLift.term C δ K r) (fun _ => C / δ^K * B) w
      (fun _ _ => mul_nonneg hc (apply_nonneg _ _))
      (fun p hp => mul_le_mul_of_nonneg_left (g p hp) hc)
    simpa only [List.map_const',List.prod_replicate] using z
  exact (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self c).trans hC)
        (by positivity))) (pow_nonneg (mul_nonneg hc hB) _))

def LocalPrice (D : Notes tr) (A : Finset Label) (C : ℝ) (K r i : ℕ)
    (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ {δ B : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ B →
    Charge A (sizeAt D i 𝒰) (tr.side i) δ r B C (C / δ^K * B)

theorem readings (h : ManyFields D) (g : ∀ V ∈ A, V ∈ D.G) :
    ∃ (C : ℝ) (K r : ℕ), 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ,
      (𝒰 : Filter ℕ) ≤ atTop → Settled D A i 𝒰 ∧ LocalPrice D A C K r i 𝒰 := by
  obtain ⟨c,K,r,hc⟩ := h A g
  refine ⟨1+|c|,K,r,by linarith [abs_nonneg c],?_⟩
  filter_upwards [hc] with i hi 𝒰 hu
  have z : Settled D A i 𝒰 := by
    intro δ hd w s
    have s' := s.margin (min_le_left δ 1)
    exact ultra_lim (hu (hi _ w (lt_min hd zero_lt_one) (min_le_right _ _)
      s'.labels s'.inside.inside s'.sep))
  refine ⟨z,?_⟩
  intro δ B hd h1 hB w s b
  refine le_of_tendsto (z hd s).norm ?_
  filter_upwards [hu (hi δ w hd h1 s.labels s.inside.inside s.sep)] with N hn
  exact hn.trans (large_budget (by linarith : |c| ≤ 1+|c|) hB hd K b)

#print axioms StripBound.value
#print axioms StripBound.sizeAt
#print axioms StripBound.Settled
#print axioms StripBound.Safe.margin
#print axioms StripBound.large_budget
#print axioms StripBound.LocalPrice
#print axioms StripBound.readings

end StripBound
end
