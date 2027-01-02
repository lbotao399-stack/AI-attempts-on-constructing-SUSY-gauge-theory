import WickJets.Matrices
import GroupedPaths.GeometricPaths

/-! All powers and the infinite Neumann tail have the same rate per step. The degree pays for marked steps, including repeated visits. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J L : Type} {A B : Paths Ω α I J} {C : Paths Ω α J L}

def Walks.series [Fintype I] [Fintype J] {F : L → Paths Ω α I J}
    (V : ∀ l, Walks (F l) K u D) {b : L → ℝ}
    (s : Summable b) (h : ∀ l, (F l).both (b l)) : Walks (Paths.series F s h) K u D :=
  fun i j => Walk.collect (fun l => V l i j) (Paths.series_summable F s h i j)

variable [Fintype I] [DecidableEq I] {T : Paths Ω α I I} (V : Walks T K u D)

def Walks.power : ∀ k : ℕ, Walks (T.power k) K u D
  | 0 => Walks.unit
  | k+1 => V.mul (Walks.power k)

def Walks.remainder {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) (ht : T.both q) (k : ℕ) :
    Walks (T.remainder hq lt ht k) K u D :=
  Walks.series (fun j => V.power (j+k)) (scalar_remainder hq lt k).summable
    (fun j => T.power_both hq ht (j+k))

def Walks.uniform {A : Paths Ω α Y J} (V : Walks A K u D)
    {ε : ℝ} (h : β ≤ α) (hε : 0 < ε) (gap : (K:ℝ)*ε ≤ α-β) (hd : 0 ≤ D) :
    family (reduce A h) K u (D*(1+ε⁻¹)) := by
  have g : ((1*K:ℕ):ℝ)*ε ≤ α-β := by simpa
  simpa only [pow_one] using
    markedFamily (A := A) h hε g hd (fun i j => (V i j).mark hd)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walks.series
#print axioms XuGap.WickJets.Walks.power
#print axioms XuGap.WickJets.Walks.remainder
#print axioms XuGap.WickJets.Walks.uniform
