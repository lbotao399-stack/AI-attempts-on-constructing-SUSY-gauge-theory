import TargetThinAnnihilator.ExtraPrice
import TargetThinAnnihilator.Suppression
import TargetThinAnnihilator.Population

/-! The separation estimate at fixed lattice radii uses a centered roster of bounded degree, one vacuum and a polynomial of the original physical word. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
    (F : α → Observable N) (w : List α) (L R : Observable N)
variable {ι : Type*} (s : Finset ι) (p : ι → List (Component N)) (b : ι → ℝ)
open TargetThinVolume
theorem physical_transfer (hc : IsCutoff c) {r : ℕ} (hr : 0 < r)
    (hw : w.Pairwise (clearance t x r)) (hs : clearWord t x F w L R β c)
    (hF : ∀ a ∈ w, Tame (F a)) (hL : Tame L) (hR : Tame R)
    (h : represents s p b β c (originalProduct F w L R)) (hb : ∀ i ∈ s, 0 ≤ b i)
    {q : ℕ} (hq : ∀ i ∈ s, (p i).length ≤ q)
    {B : ℝ} (hB : 0 ≤ B)
    {m : ℕ} (hm : (marked t x w).card ≤ m)
    (hv : ∀ P : List (Component N), P.length ≤ q + m →
      centeredPrice β c P ≤ B * ‖vacuum N β c‖)
    (small : (m:ℝ)^2 * penalty r ≤ 1) :
    ‖expectation β c (reducedProduct t x F w L R) -
      expectation β c (originalProduct F w L R)‖ ≤
    602 * ((∑ i ∈ s, b i) * (2^(q/2)*B)) * (m:ℝ)^2 * Real.exp (-rate * r) := by
  have hn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb
  have hA : 0 ≤ (∑ i ∈ s, b i) * (2^(q/2)*B) := by positivity
  have hcard : ((marked t x w).card:ℝ)^2 ≤ (m:ℝ)^2 := by gcongr
  have hh := mul_le_mul_of_nonneg_right hcard (penalty_nonneg r)
  have ht := suppression t x F w L R hc hr hw hs hF hL hR hA
    (show (0:ℝ) ≤ 2 by norm_num)
    (fun _ _ hk _ hl => extra_price s p b hc (tame_original F w L R hF hL hR)
      h hb hq hB hv hl.2.2 (hk.trans hm)) (by linarith)
  refine ht.trans ?_
  rw [show (602:ℝ) = 301 * 2 by norm_num]
  calc
    _ ≤ 301 * ((∑ i ∈ s, b i) * (2^(q/2)*B)) * (m:ℝ)^2 * 2 *
        Real.exp (-rate * r) := by gcongr
    _ = _ := by ring

theorem bounded_radii (hc : IsCutoff c) {r : ℕ} (hr : 0 < r)
    (hw : w.Pairwise (clearance t x r)) (hs : clearWord t x F w L R β c)
    (hF : ∀ a ∈ w, Tame (F a)) (hL : Tame L) (hR : Tame R)
    (h : represents s p b β c (originalProduct F w L R)) (hb : ∀ i ∈ s, 0 ≤ b i)
    {q : ℕ} (hq : ∀ i ∈ s, (p i).length ≤ q)
    {B : ℝ} (hB : 0 ≤ B)
    {d : ℕ} (hd : ∀ i ∈ w, t i ≤ d)
    (hv : ∀ P : List (Component N), P.length ≤ q + w.length * (12 * (2*d+1)^4) →
      centeredPrice β c P ≤ B * ‖vacuum N β c‖)
    (small : ((w.length * (12 * (2*d+1)^4) : ℕ):ℝ)^2 * penalty r ≤ 1) :
    ‖expectation β c (reducedProduct t x F w L R) -
      expectation β c (originalProduct F w L R)‖ ≤
    602 * ((∑ i ∈ s, b i) * (2^(q/2)*B)) *
      ((w.length * (12 * (2*d+1)^4) : ℕ):ℝ)^2 * Real.exp (-rate * r) :=
  physical_transfer t x F w L R s p b hc hr hw hs hF hL hR h hb hq hB
    (population t x w hd) hv small

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.physical_transfer
#print axioms TargetThinAnnihilator.bounded_radii
