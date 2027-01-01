import ActualOldOrderedTensorWordNative432
import NativeBound.Supply

/-! Literal original Fields(4) bare stencil atoms: a numbered ordered
list of curvature/spin derivative factors, complete invariant color
tensor contraction, no good indicator. Any averaging over derivative
orders or signed physical directions is part of the genuine finite
selected template roster; not a replacement of the original map. -/
noncomputable section
open scoped BigOperators NativeBound Classical
open LatticeGap LatticeCharacter WeightTurn LevelFlow NativeFlow NativeBound
namespace ActualOldVisiblePhysical432
open XuGap.ActualFiniteSU2OverlapU01

def actualBareTypedWord432 (l : List Letter) (c : Fin l.length → Fin 3) : List Factor :=
  List.ofFn fun i => (l.get i,c i)

def actualBareTypedAtom432 (l : List Letter)
    (f : (Fin l.length → Fin 3) → ℂ) : Raw :=
  ∑ c : Fin l.length → Fin 3, f c • word (actualBareTypedWord432 l c)

def actualBareTypedInvariant432 (l : List Letter)
    (f : (Fin l.length → Fin 3) → ℂ) : Prop :=
  ∀ (u : SU2) (b : Fin l.length → Fin 3),
    (∑ c : Fin l.length → Fin 3, f c *
      ∏ i, (adjColor u (c i) (b i):ℂ)) = f b

theorem actualBareTypedWordWeight432 (l : List Letter) (c : Fin l.length → Fin 3) :
    wordWeight (actualBareTypedWord432 l c) = (l.map Letter.weight).sum := by
  unfold actualBareTypedWord432 wordWeight
  rw [List.map_ofFn]
  rw [List.ofFn_getElem_eq_map]

theorem actualBareTypedWordTurn432 (l : List Letter) (c : Fin l.length → Fin 3)
    (u : SU2) :
    turn u (word (actualBareTypedWord432 l c)) =
      ∑ b : Fin l.length → Fin 3, (∏ i,(adjColor u (c i) (b i):ℂ)) •
        word (actualBareTypedWord432 l b) := by
  unfold word actualBareTypedWord432
  simp only [List.map_ofFn,map_list_prod,List.map_ofFn,turn_ι]
  exact actualOldOrderedTensorWord_expand432 l.length
    (fun i b=>FreeAlgebra.ι ℂ (l.get i,b))
    (fun i b=>(adjColor u (c i) b:ℂ))

theorem actualBareTypedAtomMem432 (l : List Letter)
    (f : (Fin l.length → Fin 3) → ℂ) (hInv : actualBareTypedInvariant432 l f)
    (n : ℕ) (hl : l≠[]) (hw : (l.map Letter.weight).sum=n) :
    actualBareTypedAtom432 l f ∈ polyDim n ∧
    piece n (actualBareTypedAtom432 l f)=actualBareTypedAtom432 l f := by
  constructor
  · constructor
    · unfold actualBareTypedAtom432
      apply Submodule.sum_mem
      intro c _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨actualBareTypedWord432 l c,by
        intro he
        have hlen := congrArg List.length he
        apply hl
        apply List.length_eq_zero.mp
        simpa [actualBareTypedWord432] using hlen,
        ((actualBareTypedWordWeight432 l c).trans hw).le,rfl⟩
    · intro u
      unfold actualBareTypedAtom432
      simp_rw [map_sum,map_smul,actualBareTypedWordTurn432,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [←Finset.sum_smul,hInv u b]
  · unfold actualBareTypedAtom432
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul,piece_word,actualBareTypedWordWeight432 l c,hw,if_pos rfl]

def actualBareCurvCount432 (l : List Letter) : ℕ :=
  (l.filter (fun p=>match p with | .curv ..=>true | _=>false)).length

def actualBareSpinCount432 (l : List Letter) : ℕ :=
  (l.filter (fun p=>match p with | .gluino ..=>true | _=>false)).length

variable {tr : Trajectory} {x : ℝ} {h : ℕ → ℝ}
variable {E : ℕ → ℕ → Prop} {n : ℕ}
variable {T : ∀ i N, E i N → Raw}

/-- True complete numbered finite Fields(4) expansion for this one
actual fixed basis input. The actual original triangular solve, not an
arbitrary alternative Lift, supplies the mixing and exact equality.
Each derivative ordering is a literal ordered letter list. -/
structure ActualOriginalBareRoster432 (tr : Trajectory) (x : ℝ) (h : ℕ → ℝ) (n : ℕ)
    {E : ℕ → ℕ → Prop} (T : ∀ i N, E i N → Raw) where
  count : ℕ
  letters : Fin count → List Letter
  tensor : ∀ j, (Fin (letters j).length → Fin 3) → ℂ
  invariant : ∀ j, actualBareTypedInvariant432 (letters j) (tensor j)
  nonempty : ∀ j, letters j≠[]
  weight : ∀ j, ((letters j).map Letter.weight).sum=n
  mixing : Fin count → ∀ i N,E i N → ℂ
  bounded : ∀ j, ∃ C : ℝ,0≤C ∧ ∀ i N (u : E i N), ‖mixing j i N u‖≤C
  exactSum : ∀ i N (u : E i N), T i N u =
    ∑ j, mixing j i N u •
      ((((h N)⁻¹ ^ actualBareSpinCount432 (letters j) *
        (gluon tr x N)⁻¹ ^ actualBareCurvCount432 (letters j):ℝ):ℂ) •
        actualBareTypedAtom432 (letters j) (tensor j))

def ActualOriginalBareRoster432.toExpansion (R : ActualOriginalBareRoster432 tr x h n T) :
    Expansion tr x h n T where
  count := R.count
  atom := fun j=>actualBareTypedAtom432 (R.letters j) (R.tensor j)
  boson := fun j=>actualBareCurvCount432 (R.letters j)
  fermion := fun j=>actualBareSpinCount432 (R.letters j)
  filtered := fun j=>(actualBareTypedAtomMem432 _ _ (R.invariant j) n (R.nonempty j) (R.weight j)).1
  homogeneous := fun j=>(actualBareTypedAtomMem432 _ _ (R.invariant j) n (R.nonempty j) (R.weight j)).2
  mixing := R.mixing
  bounded := R.bounded
  exactSum := R.exactSum

theorem actualOriginalBareTemplates432 (A : Design tr) (d : ℕ)
    (R : ∀ n, 0<n → n≤d → ∀ k : NativeBound.Slot n,
      Nonempty (ActualOriginalBareRoster432 tr x h n (E := A.live d)
        fun i N u => (A.run d i N u).terminal n (NativeBound.basis n k))) :
    Templates A x h d := by
  intro n hn hnd k
  obtain ⟨r⟩ := R n hn hnd k
  exact ⟨r.toExpansion⟩

end ActualOldVisiblePhysical432
