import IndexTransport.Identity
import IndexTransport.Integral

/-!
# The adjoint overlap index is divisible by four: statements

`signIndex`, `Small`, `Covered`, `kernel`, `physical_index` are those of `overlap_index_transport_20270101`, `WilsonFrame` is that of U01.
Everything is at periodic spin, over any finite site type with four commuting permutations and any finite colour type.

Open statements, ours:
* `PairExists` (a): after enough subdivisions there is a unit pair of fundamental colour vectors that is almost parallel along every edge.
* `Intertwiner` (b): such a pair gives a unitary matrix `M` between four fundamental copies and `Ad ⊕ 5·1`, and the two kernels differ by at most `8ε`.
* `FrameComm`, `SumIndex`, `CopyIndex`, `TrivialColour`: the commutators and the algebra of `signIndex`.

Named hypotheses, supplied by the subdivision side:
* `Compare`: two frames on different finite carriers, joined by a unitary matrix, have the same `signIndex`.
* `Tower`: the refined links with their edge data, and the invariance of the adjoint `signIndex`.

`four_dvd_index` joins them. Nothing here refers to a trajectory or to the measure.
-/

namespace IndexFour
noncomputable section
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01 IndexTransport

/-! ## Sites, links and frames -/

/-- A finite periodic lattice: `step μ x` is the next site in direction `μ`. -/
structure Sites (X : Type) where
  step : Fin 4 → Equiv.Perm X
  comm : ∀ μ ν x, step μ (step ν x) = step ν (step μ x)

/-- The SU(2) link from `x` to `step μ x`. It carries colour at `step μ x` back to `x`. -/
abbrev Links (X : Type) := X × Fin 4 → SU2

/-- Position, spin, colour. For `C = Fin 3` and `X = Site n` this is `Slot n`. -/
abbrev Place (X C : Type) := X × Fin 4 × C

/-- One unitary colour matrix for each link. -/
abbrev Colour (X C : Type) [Fintype C] [DecidableEq C] := X → Fin 4 → Matrix.unitaryGroup C ℂ

variable {X C D : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem kron_star {A B : Type} (M : Matrix A A ℂ) (N : Matrix B B ℂ) : star (M ⊗ₖ N) = star M ⊗ₖ star N := by
  ext i j
  simp [Matrix.star_apply]

/-- A matrix on spin. -/
def onSpin (M : SpinM) : Matrix (Place X C) (Place X C) ℂ := blockShift (Equiv.refl X) fun _ => M ⊗ₖ (1 : Matrix C C ℂ)

/-- The covariant shift, periodic (no seam sign). -/
def hop (S : Sites X) (h : Colour X C) (μ : Fin 4) : Matrix (Place X C) (Place X C) ℂ :=
  blockShift (S.step μ) fun x => (1 : SpinM) ⊗ₖ (h x μ).1

omit [Fintype X] in
/-- The entries of the shift. -/
theorem hop_apply (S : Sites X) (h : Colour X C) (μ : Fin 4) (i j : Place X C) :
    hop S h μ i j = if j.1 = S.step μ i.1 ∧ i.2.1 = j.2.1 then (h i.1 μ).1 i.2.2 j.2.2 else 0 := by
  by_cases a : j.1 = S.step μ i.1 <;> by_cases b : i.2.1 = j.2.1 <;> simp [hop, blockShift, Matrix.one_apply, a, b]

theorem onSpin_mul (A B : SpinM) : onSpin (X := X) (C := C) A * onSpin B = onSpin (A * B) := by
  simp [onSpin, blockShift_mul, ← Matrix.mul_kronecker_mul]

theorem onSpin_star (A : SpinM) : star (onSpin (X := X) (C := C) A) = onSpin (star A) := by
  simp [onSpin, blockShift_star, kron_star]

theorem onSpin_one : onSpin (X := X) (C := C) 1 = 1 := by
  simp only [onSpin, Matrix.one_kronecker_one]; exact blockShift_one

omit [Fintype X] [Fintype C] in
theorem onSpin_neg (A : SpinM) : onSpin (X := X) (C := C) (-A) = -onSpin A := by
  ext i j
  by_cases h : j.1 = i.1 <;> simp [onSpin, blockShift, h]

theorem onSpin_hop (A : SpinM) (S : Sites X) (h : Colour X C) (μ : Fin 4) : Commute (onSpin A) (hop S h μ) := by
  unfold Commute SemiconjBy onSpin hop
  rw [blockShift_mul, blockShift_mul]
  simp [← Matrix.mul_kronecker_mul]

/-- **The Wilson frame** of a lattice with colour matrices. Its `H` is the mass-one Hermitian Wilson kernel. -/
def frame (S : Sites X) (h : Colour X C) : WilsonFrame (Place X C) where
  T := hop S h
  gamma i := onSpin (gammaSpin i)
  chir := onSpin gradingSpin
  shiftL μ := blockShift_unitaryL _ _ fun x => by
    rw [kron_star, ← Matrix.mul_kronecker_mul, Matrix.mem_unitaryGroup_iff'.mp (h x μ).2]
    simp
  shiftR μ := blockShift_unitaryR _ _ fun x => by
    rw [kron_star, ← Matrix.mul_kronecker_mul, Matrix.mem_unitaryGroup_iff.mp (h x μ).2]
    simp
  gammaSA i := by rw [onSpin_star, gamma_star]
  gammaSq i := by rw [onSpin_mul, gamma_sq, onSpin_one]
  cliff i j h := by rw [onSpin_mul, onSpin_mul, gamma_cliff i j h, onSpin_neg]
  spins i j := onSpin_hop _ S h j
  chirSA := by rw [onSpin_star, grading_star]
  chirSq := by rw [onSpin_mul, grading_sq, onSpin_one]
  graded i := by rw [onSpin_mul, onSpin_mul, grading_gamma, onSpin_neg]
  signs i := onSpin_hop _ S h i

/-- The links on the fundamental colour space. -/
def fund (U : Links X) : Colour X (Fin 2) := fun x μ => ⟨fundamental (U (x, μ)), Matrix.mem_unitaryGroup_iff'.mpr (fund_unitaryL _)⟩

/-- The links on the adjoint colour space, as in `shift`. -/
def adj (U : Links X) : Colour X (Fin 3) := fun x μ => ⟨adMatrix (U (x, μ)), Matrix.mem_unitaryGroup_iff'.mpr (adjoint_unitaryL _)⟩

/-- Trivial colours. -/
def trivial (X C : Type) [Fintype C] [DecidableEq C] : Colour X C := fun _ _ => 1

/-- Several copies of one colour space. -/
def copies (h : Colour X C) (K : Type) [Fintype K] [DecidableEq K] : Colour X (C × K) := fun x μ =>
  ⟨(h x μ).1 ⊗ₖ (1 : Matrix K K ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, kron_star, ← Matrix.mul_kronecker_mul, Matrix.mem_unitaryGroup_iff.mp (h x μ).2]
    simp⟩

/-- The direct sum of two colour spaces. -/
def plus (h : Colour X C) (k : Colour X D) : Colour X (C ⊕ D) := fun x μ =>
  ⟨Matrix.fromBlocks (h x μ).1 0 0 (k x μ).1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.star_eq_conjTranspose (h x μ).1, ← Matrix.star_eq_conjTranspose (k x μ).1, Matrix.mem_unitaryGroup_iff.mp (h x μ).2,
      Matrix.mem_unitaryGroup_iff.mp (k x μ).2]
    simp⟩

/-- Four fundamental copies, dimension 8. -/
def source (U : Links X) : Colour X (Fin 2 × Fin 4) := copies (fund U) (Fin 4)

/-- `Ad ⊕ 5·1`, dimension 8. -/
def target (U : Links X) : Colour X (Fin 3 ⊕ Fin 5) := plus (adj U) (trivial X (Fin 5))

/-- All six commutators of the shifts are at most `e`. `Small` is the case `1/40`. -/
def Comm {I : Type} [Fintype I] [DecidableEq I] (W : WilsonFrame I) (e : ℝ) : Prop := ∀ i j : Fin 4, i < j → Switch (W.T i) (W.T j) e

/-- Every plaquette defect of the fundamental links is at most `e` (operator norm). -/
def Defect (S : Sites X) (U : Links X) (e : ℝ) : Prop :=
  ∀ x μ ν, ‖(fund U x μ).1 * (fund U (S.step μ x) ν).1 - (fund U x ν).1 * (fund U (S.step ν x) μ).1‖ ≤ e

/-! ## (b) Four copies -/

/-- A pair of colour vectors: the two columns. SU(2) multiplies from the left. -/
abbrev Pair := Matrix (Fin 2) (Fin 2) ℂ

/-- The squared length in `ℝ⁸`. -/
def sq (s : Pair) : ℝ := ∑ a, ∑ i, ‖s a i‖ ^ 2

/-- `s` has length one at each site and changes by at most `ε` along each edge. -/
structure Parallel (S : Sites X) (U : Links X) (s : X → Pair) (ε : ℝ) : Prop where
  unit : ∀ x, sq (s x) = 1
  edge : ∀ x μ, sq ((fund U x μ).1 * s (S.step μ x) - s x) ≤ ε ^ 2

/-- Small plaquettes make the frames of both sides admissible for `Compare`. -/
def FrameComm : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Sites X) (U : Links X), Defect S U (1/480) →
    Comm (frame S (fund U)) (1/48) ∧ Comm (frame S (source U)) (1/48) ∧ Comm (frame S (adj U)) (1/48) ∧ Comm (frame S (target U)) (1/48)

/-- **(b)** The pair gives a unitary `M`, and `M` carries one kernel to the other up to `8ε`. No smallness of the plaquettes is needed here. -/
def Intertwiner : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Sites X) (U : Links X) (s : X → Pair) (ε : ℝ), 0 ≤ ε → Parallel S U s ε →
    ∃ M : Matrix (Place X (Fin 3 ⊕ Fin 5)) (Place X (Fin 2 × Fin 4)) ℂ, Mᴴ * M = 1 ∧ M * Mᴴ = 1 ∧
      ‖(frame S (target U)).H * M - M * (frame S (source U)).H‖ ≤ 8 * ε

/-- The index of a direct sum of colours. Both parts need their gap, because `signIndex` is defined by a series. -/
def SumIndex : Prop :=
  ∀ (X C D : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype D] [DecidableEq D] [Nonempty D]
    (S : Sites X) (h : Colour X C) (k : Colour X D), Small (frame S h) → Small (frame S k) →
    signIndex (frame S (plus h k)).H = signIndex (frame S h).H + signIndex (frame S k).H

/-- The index of several copies. -/
def CopyIndex : Prop :=
  ∀ (X C K : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype K] [DecidableEq K]
    (S : Sites X) (h : Colour X C), Small (frame S h) →
    signIndex (frame S (copies h K)).H = (Fintype.card K : ℂ) * signIndex (frame S h).H

/-- Trivial colours have index 0: `H²` acts as the identity on spin, and the spin traces of `γ₅` and `γ₅γ_μ` vanish. -/
def TrivialColour : Prop :=
  ∀ (X C : Type) [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] (S : Sites X), signIndex (frame S (trivial X C)).H = 0

/-- **Hypothesis from the subdivision side**: the comparison of two finite carriers `I`, `J`. -/
def Compare : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    (W : WilsonFrame I) (V : WilsonFrame J) (M : Matrix J I ℂ), Comm W (1/48) → Comm V (1/48) → Mᴴ * M = 1 → M * Mᴴ = 1 →
    ‖V.H * M - M * W.H‖ ≤ 1/2 → signIndex V.H = signIndex W.H

/-! ## (a) The pair -/

/-- The three children of a site: `(x,0) → (x,1) → (x,2) → (step μ x, 0)`. -/
def forward (S : Sites X) (μ : Fin 4) (p : X × Fin 3) : X × Fin 3 :=
  if p.2 = 2 then (S.step μ p.1, 0) else (p.1, p.2 + 1)

def backward (S : Sites X) (μ : Fin 4) (p : X × Fin 3) : X × Fin 3 :=
  if p.2 = 0 then ((S.step μ).symm p.1, 2) else (p.1, p.2 - 1)

/-- Each edge in direction `μ` is divided into three. -/
def Sites.split (S : Sites X) (μ : Fin 4) : Sites (X × Fin 3) where
  step ν := if ν = μ then
      { toFun := forward S μ, invFun := backward S μ
        left_inv := by rintro ⟨x, k⟩; fin_cases k <;> simp [forward, backward]
        right_inv := by rintro ⟨x, k⟩; fin_cases k <;> simp [forward, backward] }
    else (S.step ν).prodCongr (Equiv.refl _)
  comm := by
    rintro ν κ ⟨x, k⟩
    by_cases a : ν = μ <;> by_cases b : κ = μ <;> fin_cases k <;> simp [a, b, forward, S.comm]

/-- The site type after `m` splits. -/
def Level (X : Type) : ℕ → Type
  | 0 => X
  | m + 1 => Level X m × Fin 3

instance levelFintype : (m : ℕ) → Fintype (Level X m)
  | 0 => inferInstanceAs (Fintype X)
  | m + 1 => letI := levelFintype m; inferInstanceAs (Fintype (Level X m × Fin 3))

instance levelDecidableEq : (m : ℕ) → DecidableEq (Level X m)
  | 0 => inferInstanceAs (DecidableEq X)
  | m + 1 => letI := levelDecidableEq m; inferInstanceAs (DecidableEq (Level X m × Fin 3))

instance levelNonempty [Nonempty X] : (m : ℕ) → Nonempty (Level X m)
  | 0 => inferInstanceAs (Nonempty X)
  | m + 1 => letI := levelNonempty m; inferInstanceAs (Nonempty (Level X m × Fin 3))

/-- The directions are divided in turn; four splits are one round. -/
def dir (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The lattice after `m` splits. -/
def Sites.level (S : Sites X) : (m : ℕ) → Sites (Level X m)
  | 0 => S
  | m + 1 => (S.level m).split (dir m)

/-- **The edge data of one split.** The old edge is the third child; the other two are trivial. A transverse link at height `k/3` lies between the lower link and the upper link
carried down, at distance at most `k/3·θ` and `(1-k/3)·θ`. No other property of the interpolation rule is used. -/
structure Split (S : Sites X) (μ : Fin 4) (U : Links X) (V : Links (X × Fin 3)) (θ : ℝ) : Prop where
  first : ∀ x, V ((x, 0), μ) = 1
  second : ∀ x, V ((x, 1), μ) = 1
  third : ∀ x, V ((x, 2), μ) = U (x, μ)
  low : ∀ x ν, ν ≠ μ → ∀ k : Fin 3, ‖(fund V (x, k) ν).1 - (fund U x ν).1‖ ≤ (k:ℝ) / 3 * θ
  high : ∀ x ν, ν ≠ μ → ∀ k : Fin 3,
    ‖(fund V (x, k) ν).1 - (fund U x μ).1 * (fund U (S.step μ x) ν).1 * star (fund U (S.step ν x) μ).1‖ ≤ (1 - (k:ℝ) / 3) * θ

/-- The corner of the unit cube at `x`: one step in each direction `μ` with `c μ = true`. -/
def corner (S : Sites X) (x : X) (c : Fin 4 → Bool) : X :=
  let go μ y := if c μ then S.step μ y else y
  go 0 (go 1 (go 2 (go 3 x)))

/-- The sixteen corners of a unit cube are different sites. True for a box whose sides are at least 2. -/
def Sites.Cubes (S : Sites X) : Prop := ∀ x, Function.Injective (corner S x)

/-- The refined links: what the pair needs of the subdivision. -/
structure Refined (S : Sites X) (U : Links X) (link : ∀ m, Links (Level X m)) : Prop where
  start : link 0 = U
  split : ∀ m, Split (S.level m) (dir m) (link m) (link (m + 1)) ((1/4) ^ (m / 4) / 95)
  small : ∀ j, Defect (S.level (4 * j)) (link (4 * j)) ((1/4) ^ j / 120)

/-- **(a)** After enough rounds there is a unit pair as parallel as we want. -/
def PairExists : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Sites X) (U : Links X) (link : ∀ m, Links (Level X m)),
    S.Cubes → Refined S U link → ∀ ε > 0, ∃ J, ∀ j ≥ J, ∃ s, Parallel (S.level (4 * j)) (link (4 * j)) s ε

/-! ## The composition -/

/-- **What the subdivision has to supply** for the field `U`: refined links, and the adjoint index does not change. -/
structure Tower (S : Sites X) (U : Links X) where
  link : ∀ m, Links (Level X m)
  refined : Refined S U link
  same : ∀ j, signIndex (frame (S.level (4 * j)) (adj (link (4 * j)))).H = signIndex (frame S (adj U)).H

/-- The open statements of this file. -/
structure Open : Prop where
  pair : PairExists
  comm : FrameComm
  inter : Intertwiner
  sum : SumIndex
  copy : CopyIndex
  trivial : TrivialColour

/-- On one lattice with an almost parallel pair: `index Ad = 4 · index E`. -/
theorem four_copies [Nonempty X] (o : Open) (c : Compare) (S : Sites X) (U : Links X) (s : X → Pair) (d : Defect S U (1/480)) (p : Parallel S U s (1/16)) :
    signIndex (frame S (adj U)).H = 4 * signIndex (frame S (fund U)).H := by
  obtain ⟨f, a, g, b⟩ := o.comm X S U d
  obtain ⟨M, l, r, e⟩ := o.inter X S U s (1/16) (by norm_num) p
  have small {I : Type} [Fintype I] [DecidableEq I] {W : WilsonFrame I} (h : Comm W (1/48)) : Small W :=
    fun i j k => (h i j k).trans (by norm_num)
  have t : Small (frame S (trivial X (Fin 5))) := fun i j _ => by
    have : hop S (trivial X (Fin 5)) i * hop S (trivial X (Fin 5)) j = hop S (trivial X (Fin 5)) j * hop S (trivial X (Fin 5)) i := by
      have q : (S.step i).trans (S.step j) = (S.step j).trans (S.step i) := Equiv.ext fun x => S.comm j i x
      simp only [hop, blockShift_mul, q]; rfl
    show ‖hop S _ i * hop S _ j - hop S _ j * hop S _ i‖ ≤ _
    rw [this, sub_self, norm_zero]; norm_num
  have h := c _ _ _ _ M a b l r (e.trans (by norm_num))
  rw [target, o.sum X (Fin 3) (Fin 5) S _ _ (small g) t, o.trivial, add_zero, source, o.copy X (Fin 2) (Fin 4) S _ (small f)] at h
  simpa using h

theorem index_four [Nonempty X] (o : Open) (c : Compare) (S : Sites X) (cubes : S.Cubes) (U : Links X) (T : Tower S U) :
    ∃ k : ℤ, signIndex (frame S (adj U)).H = 4 * (k : ℂ) := by
  obtain ⟨J, hJ⟩ := o.pair X S U T.link cubes T.refined (1/16) (by norm_num)
  obtain ⟨s, hs⟩ := hJ (J + 1) (by omega)
  have d : Defect (S.level (4 * (J + 1))) (T.link (4 * (J + 1))) (1/480) := fun x μ ν => by
    refine (T.refined.small (J + 1) x μ ν).trans ?_
    have : ((1:ℝ)/4) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ]; linarith
  have f : Small (frame (S.level (4 * (J + 1))) (fund (T.link (4 * (J + 1))))) :=
    fun i j k => ((o.comm _ _ _ d).1 i j k).trans (by norm_num)
  obtain ⟨k, hk⟩ := (covered f).integral (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (by decide : Even (4 * 2)).mul_left _)
  exact ⟨k, by rw [← T.same (J + 1), four_copies o c _ _ s d hs, hk]⟩

/-! ## The actual box -/

/-- The box of U01 with its forward steps. -/
def box (n : ℕ) [NeZero n] : Sites (Site n) where
  step := XuGap.ActualU1WilsonFrameU01.advancePerm
  comm μ ν x := (DFunLike.congr_fun (XuGap.ActualU1WilsonFrameU01.advancePerm_comm ν μ) x)

/-- The frame of the box with the adjoint links is the original operator at periodic spin. -/
theorem frame_box {n : ℕ} [NeZero n] (U : Config n) : (frame (box n) (adj U)).H = kernel U fun _ => false := by
  have t : hop (box n) (adj U) = shiftWith U fun _ => false := by
    funext μ
    ext i j
    rw [hop_apply]
    simp [shiftWith, adj, adMatrix, box, advancePerm]
  have g (A : SpinM) : onSpin (X := Site n) (C := Fin 3) A = liftSpin A := (liftSpin_block A).symm
  show onSpin gradingSpin * (-1 + ∑ μ, ((1 - (1/2:ℂ) • (hop _ _ μ + star (hop _ _ μ))) + onSpin (gammaSpin μ) * ((1/2:ℂ) • (hop _ _ μ - star (hop _ _ μ))))) = _
  simp only [t, g]
  rfl

theorem box_cubes (n : ℕ) [NeZero n] (h : 2 ≤ n) : (box n).Cubes := by
  have ne (a : Fin n) : a + 1 ≠ a := by
    intro e
    have := congrArg Fin.val (add_left_cancel (e.trans (add_zero a).symm))
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    exact one_ne_zero this
  have val (x : Site n) (u : Fin 4 → Bool) (μ : Fin 4) :
      coord (corner (box n) x u) μ = if u μ then coord x μ + 1 else coord x μ := by
    obtain ⟨a, b, c, d⟩ := x
    fin_cases μ <;> simp only [corner, box] <;> split_ifs <;>
      simp_all [XuGap.ActualU1WilsonFrameU01.advancePerm, advance, coord]
  intro x u v e
  funext μ
  have k := congrArg (coord · μ) e
  simp only [val] at k
  cases hu : u μ <;> cases hv : v μ <;> simp [hu, hv] at k ⊢
  · omega
  · omega

/-- **The actual index is divisible by four** at every field in the plaquette support. -/
theorem four_dvd_index (o : Open) (c : Compare) (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (support : gaugeDensity r.beta U ≠ 0) (T : Tower (box r.geometry.n) U) :
    4 ∣ XuGap.OriginalMeasure.indexValue r U := by
  obtain ⟨k, h⟩ := index_four o c (box r.geometry.n) (box_cubes _ r.geometry.lower) U T
  rw [frame_box, physical_index r U support] at h
  exact ⟨k, by exact_mod_cast h⟩

end
end IndexFour

#print axioms IndexFour.four_dvd_index
#print axioms IndexFour.frame_box
