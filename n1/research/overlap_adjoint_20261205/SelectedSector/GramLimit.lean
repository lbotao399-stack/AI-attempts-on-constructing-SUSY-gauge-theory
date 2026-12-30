import SelectedSector.OrderedLimits

/-! Entrywise convergence for ordered words suffices. The bra
coefficient is conjugated. Left and right supports are independent
and fixed before either limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f g : D → K → ℂ} {z w : ℂ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℕ → H} {T : H →L[ℂ] H}

def wordMatrix (u : ℕ → ℕ → ℂ) (x y : ℕ →₀ ℂ) :=
  ∑ i ∈ x.support, ∑ j ∈ y.support, (conj (x i) * y j) * u i j

theorem wordMatrix_inner (a : ℕ → H) (T : H →L[ℂ] H) (x y : ℕ →₀ ℂ) :
    wordMatrix (fun i j => ⟪a i,T (a j)⟫_ℂ) x y =
      ⟪Finsupp.linearCombination ℂ a x,T (Finsupp.linearCombination ℂ a y)⟫_ℂ := by
  simp only [wordMatrix,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Entrywise (p : Filter D) (c : D → Filter K) (a : ℕ → H) (T : H →L[ℂ] H)
    (u : D → K → ℕ → ℕ → ℂ) : Prop :=
  ∀ i j, OrderedLimit p c (fun d t => u d t i j) ⟪a i,T (a j)⟫_ℂ

theorem Entrywise.matrix {u : D → K → ℕ → ℕ → ℂ} (h : Entrywise p c a T u)
    (x y : ℕ →₀ ℂ) :
    OrderedLimit p c (fun d t => wordMatrix (u d t) x y)
      ⟪Finsupp.linearCombination ℂ a x,T (Finsupp.linearCombination ℂ a y)⟫_ℂ := by
  rw [← wordMatrix_inner]
  unfold wordMatrix
  refine OrderedLimit.sum x.support _ _ fun i _ => ?_
  exact OrderedLimit.sum y.support _ _ (fun j _ => (h i j).scale (conj (x i) * y j))

def finiteBlock (G E : ℕ → ℕ → ℂ) (b : ℝ) (x y : ℕ →₀ ℂ) : ℂ :=
  (b:ℂ) * (wordMatrix G x x + wordMatrix G y y) - 2 * wordMatrix E x y

theorem Entrywise.panel {u g : D → K → ℕ → ℕ → ℂ}
    (h : Entrywise p c a T u) (k : Entrywise p c a 1 g)
    (hd : Dense (↑(Submodule.span ℂ (range a)) : Set H))
    {b : ℝ} (hb : 0 < b)
    (bound : ∀ x y : ℕ →₀ ℂ, ∀ ε : ℝ, 0 < ε → ∃ᶠ d in p, ∃ᶠ t in c d,
      -ε ≤ (finiteBlock (g d t) (u d t) b x y).re) :
    ‖T‖ ≤ b := by
  apply panel_bound hb T a hd
  intro x y
  have hl := ((((k.matrix x x).add (k.matrix y y)).scale b).sub
    ((h.matrix x y).scale 2)).lower (bound x y)
  have hr (z : H) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) z
  simpa only [blockForm,ContinuousLinearMap.one_apply,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,hr] using hl

#print axioms XuGap.SelectedSector.wordMatrix
#print axioms XuGap.SelectedSector.wordMatrix_inner
#print axioms XuGap.SelectedSector.Entrywise
#print axioms XuGap.SelectedSector.Entrywise.matrix
#print axioms XuGap.SelectedSector.finiteBlock
#print axioms XuGap.SelectedSector.Entrywise.panel
end XuGap.SelectedSector
