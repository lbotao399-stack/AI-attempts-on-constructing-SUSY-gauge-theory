import XuGap.Sprint80WardTrace
import XuGap.Sprint40Plateau

/-!
# From a deterministic summable period sequence to the uncentered Hessian

The same refined m,a appear in the Ward calculation and the direct probe
limit. No energy convergence or equality to a separately chosen energy
sequence is an input to Plateau.
-/

noncomputable section
open Filter Topology MeasureTheory
namespace XuGap.Sprint80

/-- A nonzero component of the spin matrices with spectator integral one. -/
structure Entry (t : Spin) where
  ν : Fin 4
  α : Fin 2
  β : Fin 2
  nz : t ν α β ≠ 0

variable {t : Spin}

def Entry.value (z : Entry t) := t z.ν z.α z.β

theorem entry_exists (ht : LinearIndependent ℝ t) : Nonempty (Entry t) := by
  by_contra hn
  apply ht.ne_zero 0
  funext α β
  exact Classical.byContradiction fun h => hn ⟨⟨0,α,β,h⟩⟩

/-- At k = z_ν χ, test the *same* relative distribution on ∂_μ ∂_λ k.
The two collar terms are zero by separated conservation. -/
structure Collar (z : Entry t) (M Mt : ℂ) where
  mixed : Fin 4 → Fin 4 → ℂ
  left : ∀ j, (∑ μ, mixed μ j) = if j = z.ν then M * z.value else 0
  right : ∀ μ, (∑ j, mixed μ j) = if μ = z.ν then Mt * z.value else 0

theorem Collar.agree {z : Entry t} {M Mt : ℂ} (c : Collar z M Mt) :
    (M-Mt) * z.value = 0 := by
  have heq : M * z.value = Mt * z.value := by
    calc
      _ = ∑ j, ∑ μ, c.mixed μ j := by simp [c.left]
      _ = ∑ μ, ∑ j, c.mixed μ j := Finset.sum_comm
      _ = _ := by simp [c.right]
  rw [sub_mul, heq, sub_self]

namespace Boxes
variable (B : Boxes)

/-- d enumerates the retained exponents f d, n the cutoff tail. -/
structure Plateau (z : Entry t) (x : ℝ) (f : ℕ → ℕ) where
  m : ℕ → ℝ
  a : ℕ → ℝ
  A : ℝ
  M : ℂ
  Mt : ℂ
  rows : ℕ → ℕ → Fin 4 → ℕ
  cols : ℕ → ℕ → Fin 4 → ℕ
  probe : ∀ d n μ, Sprint40.Probe (Fin (rows d n μ)) (Fin (cols d n μ))
  ward : ∀ d, B.Ward t (f d) 0 x (m d) (a d)
  box : ∀ d, Tendsto (fun n => ∑ μ, (probe d n μ).direct) atTop (𝓝 ((m d : ℂ) * z.value))
  scale : Tendsto a atTop (𝓝 A)
  read : Tendsto (fun d => (m d : ℂ) * z.value) atTop (𝓝 (M * z.value))
  collar : Collar z M Mt

variable {B} {z : Entry t} {x : ℝ} {f : ℕ → ℕ}

def Plateau.Result (p : B.Plateau z x f) : Prop :=
  (∀ d, Tendsto (fun n => ∑ μ, (p.probe d n μ).observed)
    atTop (𝓝 ((p.m d : ℂ) * z.value))) ∧
  Tendsto (fun d => (p.m d : ℂ) * z.value) atTop (𝓝 0) ∧ p.M = 0 ∧ p.Mt = 0

theorem Plateau.solve (p : B.Plateau z x f) (h : B.Source)
    (ht : LinearIndependent ℝ t) (q : B.Selected x f) : p.Result := by
  have w : B.Reading x f p.m p.a := readingOfWard ht p.ward
  have he (d : ℕ) : (B.e (f d) 0 x : ℂ) = -(p.m d : ℂ) / (p.a d : ℂ) := by
    rw [q.identify h w, Complex.ofReal_div, Complex.ofReal_neg]
  have hz : Tendsto (fun d => (B.e (f d) 0 x : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using tendsto_ofReal_iff.mpr (q.zero 0)
  exact Sprint40.selectedPlateau p.rows p.cols p.probe
    (fun d => p.m d) (fun d => p.a d) (fun d => B.e (f d) 0 x) z.value p.A p.M p.Mt
    z.nz p.box (fun d => Complex.ofReal_ne_zero.mpr (w.pos d).ne') he
    (tendsto_ofReal_iff.mpr p.scale) hz p.read p.collar.agree

/-- Any further strictly increasing selection is permitted, including
deleting an initial segment. G can remove extra null sets for s. -/
theorem Inputs.selectedPlateau (d : B.Inputs t) (G : (ℕ → ℕ) → ℝ → Prop)
    (hg : ∀ s, B.Budget s → ∀ᵐ x ∂B.inner, G s x) :
    ∃ s, B.Budget s ∧ ∀ᵐ x ∂B.inner, G s x ∧
      ∃ k, StrictMono k ∧ B.Selected x (s ∘ k) ∧
      Tendsto (fun n => B.m (s (k n)) 0 x) atTop (𝓝 0) ∧
      ∀ j : ℕ → ℕ, StrictMono j → ∀ z : Entry t,
        ∀ p : B.Plateau z x ((s ∘ k) ∘ j), p.Result := by
  obtain ⟨s,hs,ha⟩ := d.source.forConstruction G hg
  refine ⟨s,hs,?_⟩
  filter_upwards [ha] with x hx
  obtain ⟨hG,k,hk,q,hm⟩ := hx
  exact ⟨hG,k,hk,q,hm,fun _ hj _ p => p.solve d.source d.independent (q.refine hj)⟩

end Boxes
end XuGap.Sprint80

#print axioms XuGap.Sprint80.entry_exists
#print axioms XuGap.Sprint80.Collar.agree
#print axioms XuGap.Sprint80.Boxes.Plateau.solve
#print axioms XuGap.Sprint80.Boxes.Inputs.selectedPlateau
