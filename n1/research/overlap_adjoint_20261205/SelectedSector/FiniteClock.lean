import SelectedSector.ClockEntry

/-! The finite panel uses only coefficient values indexed by words.
Every physical coefficient is read at the same period and cutoff.
No energy-projector entry or continuum-sector Gram entry is supplied. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {ι : Type} {F : ContinuumFields S.resolution ι}
variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f : D → K → List (ActualGroundAtom F) → ℂ}
    (r : ℕ → List (ActualGroundAtom F))
    {m n : ℕ} (d : TimeWeights m (1+(n:ℝ))) (q : PolynomialWords F)

theorem OrderedLimit.floor {u : D → K → ℂ} {z : ℂ} (h : OrderedLimit p c u z)
    (b : ℝ) (w : ∃ᶠ d in p, ∃ᶠ t in c d, b ≤ (u d t).re) : b ≤ z.re := by
  obtain ⟨a,ha,ta⟩ := h
  by_contra! e
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp ta).eventually (gt_mem_nhds e)
  obtain ⟨d,hd,h₁,h₂⟩ := (w.and_eventually (ha.and ht)).exists
  obtain ⟨t,h₃,h₄⟩ := (hd.and_eventually ((Complex.continuous_re.continuousAt.tendsto.comp
    h₁).eventually (gt_mem_nhds h₂))).exists
  exact not_lt_of_ge h₃ h₄

theorem matrix_limit {g : D → K → ℕ → ℕ → ℂ} {a : ℕ → ℕ → ℂ}
    (h : ∀ i j, OrderedLimit p c (fun d t => g d t i j) (a i j)) (x y : ℕ →₀ ℂ) :
    OrderedLimit p c (fun d t => wordMatrix (g d t) x y) (wordMatrix a x y) := by
  refine OrderedLimit.sum _ _ _ fun i _ => ?_
  exact OrderedLimit.sum _ _ _ fun j _ => (h i j).scale _

def wordBlock (r : ℕ → List (ActualGroundAtom F))
    (d : TimeWeights m (1+(n:ℝ))) (q : PolynomialWords F) (i j : ℕ)
    (u : List (ActualGroundAtom F) → ℂ) :=
  finiteBlock (fun k l => u (folded (r k) (r l)))
    (fun k l => clockEntry d q (r k) (r l) i j u)

theorem WordLimits.block (h : WordLimits F p c f)
    (i j : ℕ) (b : ℝ) (x y : ℕ →₀ ℂ)
    {A : CoreField S.resolution.smooth} (v : exactWords q A) :
    OrderedLimit p c (fun D t => wordBlock r d q i j (f D t) b x y)
      (finiteBlock (fun k l => ⟪value F (r k),value F (r l)⟫_ℂ)
        (fun k l => ⟪(d.word (r k) i:H),(A.act (d.word (r l) j):H)⟫_ℂ) b x y) := by
  have hb (k l : ℕ) : OrderedLimit p c (fun a t => f a t (folded (r k) (r l)))
      ⟪value F (r k),value F (r l)⟫_ℂ := by
    rw [←folded_inner F rfl]; exact h _
  have hz (k l : ℕ) := h.clock d q (r k) (r l) i j v
  unfold wordBlock finiteBlock
  exact (((matrix_limit hb x x).add (matrix_limit hb y y)).scale b).sub
    ((matrix_limit hz x y).scale 2)

def ClockPositive (p : Filter D) (c : D → Filter K)
    (f : D → K → List (ActualGroundAtom F) → ℂ) (r : ℕ → List (ActualGroundAtom F))
    (d : TimeWeights m (1+(n:ℝ))) (q : PolynomialWords F) (b : ℝ) : Prop :=
  ∀ x y : ℕ →₀ ℂ, ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, ∃ᶠ j in atTop,
    ∃ᶠ D in p, ∃ᶠ t in c D, -ε ≤ (wordBlock r d q i j (f D t) b x y).re

theorem WordLimits.cut (h : WordLimits F p c f)
    (hd : Dense (↑(Submodule.span ℂ (range fun i => value F (r i))) : Set H))
    (t : Translates S F) (hv : S.cut 0 F.vacuum = F.vacuum)
    {A : CoreField S.resolution.smooth} (v : exactWords q A)
    {b : ℝ} (hb : 0 < b) (hp : ClockPositive p c f r d q b) :
    ‖S.dampedCut m (A.corner physicalUnit) n‖ ≤ b := by
  let g := fun (i j k l : ℕ) => ⟪(d.word (r k) i:H),(A.act (d.word (r l) j):H)⟫_ℂ
  have he : Entrywise atTop (fun _ => atTop) (fun i => value F (r i))
      (S.dampedCut m (A.corner physicalUnit) n) g :=
    fun k l => d.entry A _ _ t hv
  let gram := fun (_ _ k l : ℕ) => ⟪value F (r k),value F (r l)⟫_ℂ
  have hG : Entrywise atTop (fun _ => atTop) (fun i => value F (r i)) 1 gram :=
    fun k l => ⟨_,Eventually.of_forall fun _ => tendsto_const_nhds,tendsto_const_nhds⟩
  apply he.panel hG hd hb
  intro x y ε hε
  apply (hp x y ε hε).mono
  intro i hi
  exact hi.mono fun j hj => (h.block r d q i j b x y v).floor _ hj

#print axioms XuGap.SelectedSector.OrderedLimit.floor
#print axioms XuGap.SelectedSector.matrix_limit
#print axioms XuGap.SelectedSector.wordBlock
#print axioms XuGap.SelectedSector.WordLimits.block
#print axioms XuGap.SelectedSector.ClockPositive
#print axioms XuGap.SelectedSector.WordLimits.cut
end XuGap.SelectedSector
