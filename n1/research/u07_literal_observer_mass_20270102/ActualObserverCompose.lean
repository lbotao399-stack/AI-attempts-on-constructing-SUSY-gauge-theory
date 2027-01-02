import n1.research.u07_literal_observer_mass_20270102.NativeBinding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Perm

/-!
Literal two consecutive native observer path rosters. Each path occurrence
retains its own intermediate site, tail/digit and ordered transport. This
is the exact local composition theorem for the finite product, not a
generator of the actual selected nonlinear auxiliary history.
-/
noncomputable section
open scoped Matrix BigOperators
open Finset
namespace U07ActualObserverCompose
open XuGap.ActualFiniteSU2OverlapU01
open U07NativeBinding

abbrev StepLabel (n L : ℕ) (Tail : Type*) := Site (n*L) × (Tail × Site L)
abbrev C12 := U07NativeTransport.C12

/-- The actual J-2 remaining centered probability boxes are retained
as distinct digit records, together with the actual coordinate-order
permutation. Repeated endpoints and even coincident paths remain separate. -/
abbrev OriginalBoxTail (L J : ℕ) := (Fin J → Site L) × Equiv.Perm (Fin 4)

/-- Every coordinate order, even with a zero coordinate displacement,
is counted as an original labelled occurrence of the smoothing law. -/
theorem original_box_tail_count (L J : ℕ) :
    Fintype.card (OriginalBoxTail L J) = (L^4)^J * 24 := by
  classical
  have hs : Fintype.card (Site L) = L^4 := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    ring
  unfold OriginalBoxTail
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hs,
    Fintype.card_perm,Fintype.card_fin]
  norm_num

def originalBoxOffset (n L J : ℕ) [NeZero (n*L)]
    (q : OriginalBoxTail L J) : U07LiteralObserver.Fine n L := fun a =>
  -((L/2 : ℕ) : ZMod (n*L)) +
    (∑ b : Fin J, (((coord (q.1 b) a).val : ℕ) : ZMod (n*L)) -
      ((L/2 : ℕ) : ZMod (n*L)))

/-- The initial box is uniform modulo L, and the other J centered
digits produce exactly the literal total displacement, not an arbitrary
translation-equivariant smoothing assumption. The initial -floor(L/2)
is present in originalBoxOffset; J copies occur inside the sum. -/
theorem original_box_endpoint (n L J : ℕ) [NeZero (n*L)]
    (q : OriginalBoxTail L J) (r : Site n) (d : Site L) (a : Fin 4) :
    ZMod.finEquiv (n*L) (coord (actualChild n L (originalBoxOffset n L J q) (r,d)) a) =
      ((L*(coord r a).val : ℕ) : ZMod (n*L)) +
      ((((coord d a).val : ℕ) : ZMod (n*L)) - ((L/2 : ℕ) : ZMod (n*L))) +
      (∑ b : Fin J, (((coord (q.1 b) a).val : ℕ) : ZMod (n*L)) -
        ((L/2 : ℕ) : ZMod (n*L))) := by
  rw [actual_child_coordinates, Nat.cast_add]
  unfold originalBoxOffset
  abel

/-- Bands §1 fixes J_s≥6; the first probability box and J_s−2
remaining ones give exactly J_s−1 boxes in the original field row. -/
abbrev StageBoxTail (L J_s : ℕ) := OriginalBoxTail L (J_s-2)

theorem stage_box_count (L J_s : ℕ) (hJ : 6 ≤ J_s) :
    Fintype.card (StageBoxTail L J_s) * L^4 = (L^4)^(J_s-1) * 24 := by
  unfold StageBoxTail
  rw [original_box_tail_count]
  have he : J_s - 1 = J_s - 2 + 1 := by omega
  rw [he,pow_succ]
  ring

def signedBoxDisplacement (L J : ℕ) (q : OriginalBoxTail L J)
    (d : Site L) (a : Fin 4) : ℤ :=
  ((coord d a).val : ℤ) - (L/2 : ℕ) +
    (∑ b : Fin J, ((coord (q.1 b) a).val : ℤ) - (L/2 : ℕ))

def liftedPrefixCount (n L J : ℕ) (q : OriginalBoxTail L J) (r : Site n)
    (d : Site L) (k : ℕ) (a : Fin 4) : ℤ :=
  (L * (coord r a).val : ℕ) +
    if (q.2.symm a).val < k then signedBoxDisplacement L J q d a else 0

def liftedPrefix (n L J : ℕ) (q : OriginalBoxTail L J) (r : Site n)
    (d : Site L) (k : Fin 4) (a : Fin 4) : ℤ :=
  liftedPrefixCount n L J q r d k.val a

theorem lifted_prefix_step (n L J : ℕ) (q : OriginalBoxTail L J)
    (r : Site n) (d : Site L) (k a : Fin 4) :
    liftedPrefixCount n L J q r d (k.val+1) a =
      liftedPrefix n L J q r d k a +
        if a=q.2 k then signedBoxDisplacement L J q d a else 0 := by
  by_cases h : a=q.2 k
  · subst a
    simp [liftedPrefixCount,liftedPrefix]
  · have ha : (q.2.symm a).val ≠ k.val := by
      intro he
      have hh : q.2.symm a = k := Fin.ext he
      have hq := congrArg q.2 hh
      exact h (by simpa only [Equiv.apply_symm_apply] using hq)
    have ht : (q.2.symm a).val < k.val+1 ↔ (q.2.symm a).val < k.val := by omega
    simp [liftedPrefixCount,liftedPrefix,ht,h]

theorem lifted_prefix_start (n L J : ℕ) (q : OriginalBoxTail L J)
    (r : Site n) (d : Site L) (a : Fin 4) :
    liftedPrefixCount n L J q r d 0 a = (L * (coord r a).val : ℕ) := by
  simp [liftedPrefixCount]

theorem lifted_prefix_finish (n L J : ℕ) (q : OriginalBoxTail L J)
    (r : Site n) (d : Site L) (a : Fin 4) :
    liftedPrefixCount n L J q r d 4 a =
      (L * (coord r a).val : ℕ) + signedBoxDisplacement L J q d a := by
  rw [liftedPrefixCount,if_pos (q.2.symm a).isLt]

def liftedOriginalSite (n L : ℕ) [NeZero (n*L)] (x : Fin 4 → ℤ) :
    Site (n*L) :=
  (U07LiteralObserver.fineCoordinates n L).symm
    (fun a => (x a : ZMod (n*L)))

/-- The literal positive-link base of each occurrence on the k-th
coordinate segment. Negative travel records its predecessor; a full
winding keeps every edge occurrence, not a shortest-path substitute. -/
def originalSegment (n L J : ℕ) [NeZero (n*L)]
    (q : OriginalBoxTail L J) (r : Site n) (d : Site L) (k : Fin 4) :
    List (PathStep (n*L)) :=
  let a := q.2 k
  let δ := signedBoxDisplacement L J q d a
  (List.range δ.natAbs).map fun l =>
    (liftedOriginalSite n L (fun b => liftedPrefix n L J q r d k b +
      if b=a then (if 0 ≤ δ then (l:ℤ) else -((l:ℤ)+1)) else 0),
      a, decide (0 ≤ δ))

def originalPathSteps (n L J : ℕ) [NeZero (n*L)]
    (q : OriginalBoxTail L J) (r : Site n) (d : Site L) :
    List (PathStep (n*L)) :=
  (List.ofFn (originalSegment n L J q r d)).flatten

theorem original_segment_length (n L J : ℕ) [NeZero (n*L)]
    (q : OriginalBoxTail L J) (r : Site n) (d : Site L) (k : Fin 4) :
    (originalSegment n L J q r d k).length =
      (signedBoxDisplacement L J q d (q.2 k)).natAbs := by
  simp [originalSegment]

/-- Exact total lift endpoint, with the original centered prefix,
integer lift retained through every signed segment and only then
reduced modulo the actual physical torus. -/
theorem original_signed_endpoint (n L J : ℕ) [NeZero (n*L)]
    (q : OriginalBoxTail L J) (r : Site n) (d : Site L) (a : Fin 4) :
    ZMod.finEquiv (n*L) (coord (actualChild n L (originalBoxOffset n L J q) (r,d)) a) =
      ((L * (coord r a).val : ℕ) : ZMod (n*L)) +
      (signedBoxDisplacement L J q d a : ZMod (n*L)) := by
  rw [original_box_endpoint]
  simp only [signedBoxDisplacement, Int.cast_add,Int.cast_sub,Int.cast_natCast,
    Int.cast_sum]
  abel

theorem original_path_terminal_site (n L J : ℕ) [NeZero (n*L)]
    (q : OriginalBoxTail L J) (r : Site n) (d : Site L) :
    liftedOriginalSite n L (liftedPrefixCount n L J q r d 4) =
      actualChild n L (originalBoxOffset n L J q) (r,d) := by
  apply (U07LiteralObserver.fineCoordinates n L).injective
  rw [liftedOriginalSite,Equiv.apply_symm_apply]
  funext a
  change ((liftedPrefixCount n L J q r d 4 a : ℤ) : ZMod (n*L)) =
    ZMod.finEquiv (n*L) (coord (actualChild n L (originalBoxOffset n L J q) (r,d)) a)
  rw [lifted_prefix_finish,Int.cast_add,Int.cast_natCast,original_signed_endpoint]

theorem original_path_unitary (n L J : ℕ) [NeZero (n*L)]
    (U : Config (n*L)) (q : OriginalBoxTail L J) (r : Site n) (d : Site L) :
    star (actualPath U (originalPathSteps n L J q r d)) *
      actualPath U (originalPathSteps n L J q r d) = 1 :=
  actual_path_unitary U _

/-- Exact scalar probability of each original nonzero path label.
The remaining boxes and the coordinate-order average are counted,
rather than silently collapsing equal endpoints. -/
theorem original_stage_weight (n L J_s : ℕ) [NeZero L] [NeZero (n*L)]
    (hJ : 6 ≤ J_s) (r : Site n) (d : Site L) (q : StageBoxTail L J_s) :
    actualStepWeight n L (originalBoxOffset n L (J_s-2)) r
      (actualChild n L (originalBoxOffset n L (J_s-2) q) (r,d),q,d) =
      ((((L:ℝ)^4)^(J_s-1))*24)⁻¹ := by
  unfold actualStepWeight
  rw [if_pos rfl]
  change (Fintype.card (StageBoxTail L J_s):ℝ)⁻¹ / (L:ℝ)^4 = _
  have h : (Fintype.card (StageBoxTail L J_s):ℝ) * (L:ℝ)^4 =
      (((L:ℝ)^4)^(J_s-1))*24 := by
    exact_mod_cast stage_box_count L J_s hJ
  rw [← h]
  have hc : (Fintype.card (StageBoxTail L J_s):ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp [hc,hl]

variable {n L₁ L₂ : ℕ} [NeZero (n*L₁)] [NeZero ((n*L₁)*L₂)]
variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def endpointMass (n L : ℕ) [NeZero (n*L)] {Q : Type*} [Fintype Q] [Nonempty Q]
    (tail : Q → U07LiteralObserver.Fine n L) (r : Site n) (z : Site (n*L)) : ℝ :=
  ∑ q : Q × Site L, actualStepWeight n L tail r (z,q)

theorem endpoint_row (n L : ℕ) [NeZero (n*L)] {Q : Type*}
    [Fintype Q] [Nonempty Q] (tail : Q → U07LiteralObserver.Fine n L) (r : Site n) :
    (∑ z, endpointMass n L tail r z) = 1 := by
  simpa only [endpointMass,Fintype.sum_prod_type] using actual_weight_row n L tail r

theorem endpoint_column (n L : ℕ) [NeZero (n*L)] {Q : Type*}
    [Fintype Q] [Nonempty Q] (tail : Q → U07LiteralObserver.Fine n L) (z : Site (n*L)) :
    (L:ℝ)^4 * (∑ r, endpointMass n L tail r z) = 1 :=
  actual_weight_column n L tail z

variable (tail₁ : A → U07LiteralObserver.Fine n L₁)
  (tail₂ : B → U07LiteralObserver.Fine (n*L₁) L₂)

/-- Native lexical roster with the actual intermediate endpoint in the
first path label and the final endpoint in the second. -/
def twoStepWeight (r : Site n)
    (a : StepLabel n L₁ A × StepLabel (n*L₁) L₂ B) : ℝ :=
  actualStepWeight n L₁ tail₁ r a.1 *
    actualStepWeight (n*L₁) L₂ tail₂ a.1.1 a.2

theorem twoStepWeight_nonneg (r : Site n)
    (a : StepLabel n L₁ A × StepLabel (n*L₁) L₂ B) :
    0 ≤ twoStepWeight tail₁ tail₂ r a := by
  unfold twoStepWeight actualStepWeight
  split <;> split <;> positivity

theorem twoStepWeight_row (r : Site n) :
    (∑ a, twoStepWeight tail₁ tail₂ r a) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [twoStepWeight,← Finset.mul_sum,actual_weight_row,mul_one]

def twoStepEndpoint (r : Site n) (z : Site ((n*L₁)*L₂)) : ℝ :=
  ∑ j : Site (n*L₁), endpointMass n L₁ tail₁ r j *
    endpointMass (n*L₁) L₂ tail₂ j z

theorem twoStepEndpoint_row (r : Site n) :
    (∑ z, twoStepEndpoint tail₁ tail₂ r z) = 1 := by
  unfold twoStepEndpoint
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,endpoint_row,mul_one]

theorem twoStepEndpoint_column (z : Site ((n*L₁)*L₂)) :
    (L₁:ℝ)^4 * (L₂:ℝ)^4 * (∑ r, twoStepEndpoint tail₁ tail₂ r z) = 1 := by
  let p : Site n → Site (n*L₁) → ℝ := endpointMass n L₁ tail₁
  let q : Site (n*L₁) → Site ((n*L₁)*L₂) → ℝ :=
    endpointMass (n*L₁) L₂ tail₂
  change (L₁:ℝ)^4 * (L₂:ℝ)^4 * (∑ r, ∑ j, p r j * q j z) = 1
  rw [Finset.sum_comm]
  calc
    _ = (L₂:ℝ)^4 *
        (∑ j, ((L₁:ℝ)^4 * ∑ r, p r j) * q j z) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp only [p,q,endpoint_column,one_mul]

/-- The receiver's outer endpoint can be kept separate, so its column
mass is literally that of the two-step distribution, not a different
marginal of independently drawn transports. -/
theorem twoStepEndpoint_eq_roster (r : Site n) (z : Site ((n*L₁)*L₂)) :
    twoStepEndpoint tail₁ tail₂ r z =
      ∑ a₁ : StepLabel n L₁ A, ∑ q : B × Site L₂,
        twoStepWeight tail₁ tail₂ r (a₁,(z,q)) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  unfold twoStepEndpoint endpointMass twoStepWeight
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

/-- The actual signed ordered lattice transports of each labelled path
are those of NativeBinding.actualPath. No gauge-dependent optimization
of the underlying records or equality of two different samples. -/
def pathBlock (n L : ℕ) [NeZero (n*L)] {Q : Type*} [Fintype Q] [Nonempty Q]
    (tail : Q → U07LiteralObserver.Fine n L) (U : Config (n*L))
    (paths : Site n → StepLabel n L Q → List (PathStep (n*L)))
    (r : Site n) (z : Site (n*L)) : C12 :=
  ∑ q : Q × Site L,
      (actualStepWeight n L tail r (z,q):ℂ) • actualPath U (paths r (z,q))

/-- The original stage's normalized probability block, with the
actual straight coordinate orders and AP signs generated from the
same digit records. Multiplying by the literal L^(3/2)e^(z/2)
recovers the physical field column. -/
def originalStageBlock (n L J_s : ℕ) [NeZero L] [NeZero (n*L)]
    (U : Config (n*L)) (r : Site n) (z : Site (n*L)) : C12 :=
  pathBlock n L (originalBoxOffset n L (J_s-2)) U
    (fun r a => originalPathSteps n L (J_s-2) a.2.1 r a.2.2) r z

variable (U₁ : Config (n*L₁)) (U₂ : Config ((n*L₁)*L₂))
  (path₁ : Site n → StepLabel n L₁ A → List (PathStep (n*L₁)))
  (path₂ : Site (n*L₁) → StepLabel (n*L₁) L₂ B → List (PathStep ((n*L₁)*L₂)))

/-- A product of the two actual block rows is the sum of *all*
labelled transport products with their exact positive product weights.
Order is first left output transport then second right input transport. -/
theorem twoStepBlock_eq_roster (r : Site n) (z : Site ((n*L₁)*L₂)) :
    (∑ j, pathBlock n L₁ tail₁ U₁ path₁ r j *
        pathBlock (n*L₁) L₂ tail₂ U₂ path₂ j z) =
      ∑ a₁ : StepLabel n L₁ A, ∑ q : B × Site L₂,
        (twoStepWeight tail₁ tail₂ r (a₁,(z,q)):ℂ) •
          (actualPath U₁ (path₁ r a₁) * actualPath U₂ (path₂ a₁.1 (z,q))) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  unfold pathBlock twoStepWeight
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Complex.ofReal_mul]
  simp only [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun c : ℂ => c •
    (actualPath U₁ (path₁ r (x,a)) * actualPath U₂ (path₂ x (z,b)))) (mul_comm _ _)

/-- Two actual original field columns, before their physical scalar
factors, with every original digit/history label and every ordered
signed transport retained. This is the source-specific instance of
the generic rectangular composition, not an optimally chosen path. -/
theorem original_stages_eq_roster (n L₁ L₂ J₁ J₂ : ℕ)
    [NeZero L₁] [NeZero L₂] [NeZero (n*L₁)] [NeZero ((n*L₁)*L₂)]
    (U₁ : Config (n*L₁)) (U₂ : Config ((n*L₁)*L₂))
    (r : Site n) (z : Site ((n*L₁)*L₂)) :
    (∑ j, originalStageBlock n L₁ J₁ U₁ r j *
        originalStageBlock (n*L₁) L₂ J₂ U₂ j z) =
      ∑ a₁ : StepLabel n L₁ (StageBoxTail L₁ J₁),
        ∑ q : StageBoxTail L₂ J₂ × Site L₂,
          (twoStepWeight (originalBoxOffset n L₁ (J₁-2))
            (originalBoxOffset (n*L₁) L₂ (J₂-2)) r (a₁,(z,q)):ℂ) •
          (actualPath U₁ (originalPathSteps n L₁ (J₁-2) a₁.2.1 r a₁.2.2) *
            actualPath U₂ (originalPathSteps (n*L₁) L₂ (J₂-2)
              q.1 a₁.1 q.2)) := by
  exact twoStepBlock_eq_roster (originalBoxOffset n L₁ (J₁-2))
    (originalBoxOffset (n*L₁) L₂ (J₂-2)) U₁ U₂
    (fun r a => originalPathSteps n L₁ (J₁-2) a.2.1 r a.2.2)
    (fun j a => originalPathSteps (n*L₁) L₂ (J₂-2) a.2.1 j a.2.2) r z

/- The original actual positive path probabilities are independent of
the choice of the two actual gauge transports. Every ordered path
product is still unitary with its actual net AP winding signs. -/
omit [NeZero (n * L₁)] [NeZero (n * L₁ * L₂)] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] in
theorem twoStepPath_unitary (r : Site n) (a₁ : StepLabel n L₁ A)
    (a₂ : StepLabel (n*L₁) L₂ B) :
    star (actualPath U₁ (path₁ r a₁) * actualPath U₂ (path₂ a₁.1 a₂)) *
      (actualPath U₁ (path₁ r a₁) * actualPath U₂ (path₂ a₁.1 a₂)) = 1 := by
  have h1 : star (actualPath U₁ (path₁ r a₁)) * actualPath U₁ (path₁ r a₁) = 1 :=
    actual_path_unitary U₁ (path₁ r a₁)
  have h2 : star (actualPath U₂ (path₂ a₁.1 a₂)) * actualPath U₂ (path₂ a₁.1 a₂) = 1 :=
    actual_path_unitary U₂ (path₂ a₁.1 a₂)
  rw [star_mul,mul_assoc,← mul_assoc (star (actualPath U₁ (path₁ r a₁))),h1,
    one_mul,h2]

/-- The block entries in the actual U01 Slot order: the native signed
spin transport was represented internally with color first. -/
def flattenBlocks {n k : ℕ} (T : Site n → Site k → C12) :
    Matrix (Slot n) (Slot k) ℂ :=
  fun i j => T i.1 j.1 (i.2.2,i.2.1) (j.2.2,j.2.1)

theorem flatten_comp {n k m : ℕ} (T : Site n → Site k → C12)
    (S : Site k → Site m → C12) :
    flattenBlocks T * flattenBlocks S =
      flattenBlocks (fun x z => ∑ y : Site k, T x y * S y z) := by
  ext i j
  simp only [flattenBlocks,Matrix.mul_apply,Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  exact (Equiv.prodComm (Fin 4) (Fin 3)).sum_comp
    (fun p => T i.1 y (i.2.2,i.2.1) p * S y j.1 p (j.2.2,j.2.1))

/-- Actual physical graded column normalization:
B=e^(W/2) R^(3/2) times the raw normalized-probability row.
The Euclidean unit-normalized column uses R², hence its
extra scalar is e^(W/2)/sqrt R. This identity composes across
the original actual steps with cumulative W, no independent wave. -/
def physicalScale (R W : ℝ) : ℝ := Real.exp (W/2) / Real.sqrt R

theorem physicalScale_mul {a b w v : ℝ} (ha : 0 < a) :
    physicalScale a w * physicalScale b v = physicalScale (a*b) (w+v) := by
  unfold physicalScale
  rw [Real.sqrt_mul ha.le,div_mul_div_comm,← Real.exp_add]
  have he : w/2+v/2=(w+v)/2 := by ring
  rw [he]

#print axioms U07ActualObserverCompose.original_box_tail_count
#print axioms U07ActualObserverCompose.original_box_endpoint
#print axioms U07ActualObserverCompose.stage_box_count
#print axioms U07ActualObserverCompose.original_stage_weight
#print axioms U07ActualObserverCompose.lifted_prefix_step
#print axioms U07ActualObserverCompose.lifted_prefix_start
#print axioms U07ActualObserverCompose.lifted_prefix_finish
#print axioms U07ActualObserverCompose.original_segment_length
#print axioms U07ActualObserverCompose.original_path_terminal_site
#print axioms U07ActualObserverCompose.original_signed_endpoint
#print axioms U07ActualObserverCompose.original_path_unitary
#print axioms U07ActualObserverCompose.endpoint_row
#print axioms U07ActualObserverCompose.endpoint_column
#print axioms U07ActualObserverCompose.twoStepWeight_row
#print axioms U07ActualObserverCompose.twoStepEndpoint_column
#print axioms U07ActualObserverCompose.twoStepEndpoint_eq_roster
#print axioms U07ActualObserverCompose.twoStepBlock_eq_roster
#print axioms U07ActualObserverCompose.original_stages_eq_roster
#print axioms U07ActualObserverCompose.twoStepPath_unitary
#print axioms U07ActualObserverCompose.flatten_comp
#print axioms U07ActualObserverCompose.physicalScale_mul
end U07ActualObserverCompose
