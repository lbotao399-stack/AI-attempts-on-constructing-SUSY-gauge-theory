import ActualHardTwoIntegral

/-! Actual literal all-label marked hard-two source, including the true
fine plaquette Fλ stencils. Coarse spin words are held exactly. All
normalization is after one joined coefficient integral; no product of
separately integrated marker means. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators

variable (N : ℕ+)

theorem fieldStrength_continuous (x : Paper.Lattice N) (ρ σ : Fin 4) (a : Fin 3) :
    Continuous (fun U : Paper.GaugeField (N*2)=>Paper.fieldStrength U x ρ σ a) := by
  unfold Paper.fieldStrength
  have h := Paper.plaquette_continuous (M:=N*2) (Paper.fineSite x) ρ σ
  exact (Continuous.matrix_trace (continuous_const.mul (continuous_subtype_val.comp h))).div_const _

theorem fineScalar_bounded (q : Paper.GaugeField (N*2)→ℂ) (hq : Continuous q) :
    ∃ B,∀ U,‖q U‖≤B := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  exact ⟨C,fun U=>hC U (Set.mem_univ _)⟩

theorem latticeField_tame (x : Paper.Lattice N) (l : Paper.Field) :
    Paper.Tame (fun U : Paper.GaugeField (N*2)=>Paper.latticeField x U l) := by
  cases l with
  | bilinear u =>
    exact Paper.tame_const (Paper.latticeField x (Paper.trivialField (N*2)) (.bilinear u))
  | strength ρ σ α =>
    change Paper.Tame (fun U : Paper.GaugeField (N*2)=>
      ∑ a : Fin 3,Paper.fieldStrength U x ρ σ a • Paper.gluino (x,α,a))
    apply Paper.Tame.sum
    intro col
    exact Paper.Tame.smul (fieldStrength_continuous N x ρ σ col).measurable
      (fineScalar_bounded N _ (fieldStrength_continuous N x ρ σ col))
      (Paper.tame_const (Paper.gluino (x,α,col)))

theorem tame_ordered_word (l : List (Paper.GaugeField (N*2)→Paper.Grassmann N))
    (h : ∀ F∈l,Paper.Tame F) :
    Paper.Tame (fun U=>(l.map (fun f=>f U)).prod) := by
  induction l with
  | nil => exact Paper.tame_const 1
  | cons f l ih =>
    exact Paper.Tame.mul (h f (by simp)) (ih (fun g hg=>h g (by simp [hg])))

def literalRenormWord {k : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Fin k→Paper.Lattice N) (l : Fin k→Paper.Field) (U : Paper.GaugeField (N*2)) :
    Paper.Grassmann N :=
  (List.ofFn fun j => ∑ m,Z (l j) m • Paper.latticeField (x j) U m).prod

theorem literalRenormWord_tame {k : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Fin k→Paper.Lattice N) (l : Fin k→Paper.Field) :
    Paper.Tame (literalRenormWord N Z x l) := by
  let fs : List (Paper.GaugeField (N*2)→Paper.Grassmann N) :=
    List.ofFn (fun j U=>∑ m,Z (l j) m • Paper.latticeField (x j) U m)
  have h : ∀ f∈fs,Paper.Tame f := by
    intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    apply Paper.Tame.sum
    intro m
    exact Paper.Tame.smul measurable_const ⟨‖Z (l j) m‖,fun _=>le_rfl⟩
      (latticeField_tame N (x j) m)
  have e := tame_ordered_word N fs h
  have he : (fun U=>(fs.map (fun f=>f U)).prod) = literalRenormWord N Z x l := by
    funext U
    unfold fs literalRenormWord
    rw [List.map_ofFn]
    rfl
  rw [←he]
  exact e

/-- Exact all-degree actual sampled source on the same physical fine
law, same renormalization Z and same signed total vacuum. Unlike a
product of conditional normalized insertions, the inner R integral
contains the entire actual word. -/
theorem actual_hardTwo_correlation {k : ℕ} (a β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k→Paper.Field)
    (f : (Fin k→Paper.Space)→ℂ) :
    Paper.latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin k→Paper.Lattice N,(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*
        (hardTwoIntegral N β c (literalRenormWord N Z x l) /
          hardTwoIntegral N β c (fun _=>1)) := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  rw [show (fun U=> (List.ofFn fun j=>∑ m,Z (l j) m • Paper.latticeField (x j) U m).prod) =
      literalRenormWord N Z x l from rfl]
  rw [actual_hardTwo_expectation N β hc _ (literalRenormWord_tame N Z x l)]

/-- The true coordinate-resolved microscopic marker. Strength has
its actual fine gauge factor and coarse one-gluino slot; bilinear is
the exact corrected coarse polynomial and gauge factor one. -/
inductive RawPhysicalMark (N : ℕ+) where
  | bilinear (x : Paper.Lattice N) (u : Bool)
  | strength (x : Paper.Lattice N) (ρ σ α : Fin 4) (color : Fin 3)

def markGaugeFactor (m : RawPhysicalMark N) (U : Paper.GaugeField (N*2)) : ℂ :=
  match m with
  | .bilinear _ _ => 1
  | .strength x ρ σ _ col => Paper.fieldStrength U x ρ σ col

def markHeldSpin (m : RawPhysicalMark N) : Paper.Grassmann N :=
  match m with
  | .bilinear x u=>Paper.latticeField x (Paper.trivialField (N*2)) (.bilinear u)
  | .strength x _ _ α col=>Paper.gluino (x,α,col)

def rawPhysicalWord (l : List (RawPhysicalMark N)) (U : Paper.GaugeField (N*2)) : Paper.Grassmann N :=
  (l.map (fun m=>markGaugeFactor N m U • markHeldSpin N m)).prod

def jointGaugeWord (l : List (RawPhysicalMark N)) (U : Paper.GaugeField (N*2)) : ℂ :=
  (l.map (fun m=>markGaugeFactor N m U)).prod

def heldSpinWord (l : List (RawPhysicalMark N)) : Paper.Grassmann N :=
  (l.map (markHeldSpin N)).prod

theorem markGaugeFactor_continuous (m : RawPhysicalMark N) :
    Continuous (markGaugeFactor N m) := by
  cases m with
  | bilinear x u=>exact continuous_const
  | strength x ρ σ α col=>exact fieldStrength_continuous N x ρ σ col

theorem jointGaugeWord_continuous (l : List (RawPhysicalMark N)) :
    Continuous (jointGaugeWord N l) := by
  induction l with
  | nil=>exact continuous_const
  | cons m l ih=>exact (markGaugeFactor_continuous N m).mul ih

theorem rawPhysicalWord_eq (l : List (RawPhysicalMark N)) (U : Paper.GaugeField (N*2)) :
    rawPhysicalWord N l U=jointGaugeWord N l U • heldSpinWord N l := by
  induction l with
  | nil=>simp [rawPhysicalWord,jointGaugeWord,heldSpinWord]
  | cons m l ih=>
    change (markGaugeFactor N m U • markHeldSpin N m)*rawPhysicalWord N l U =
      (markGaugeFactor N m U*jointGaugeWord N l U) • (markHeldSpin N m*heldSpinWord N l)
    rw [ih,smul_mul_smul_comm]

/-- Every literal strength mark is the sum of these exact color-resolved
physical components, not a coarse clover. Bilinear is an unchanged
corrected coarse polynomial even at this first step. -/
theorem literal_strength_components (x : Paper.Lattice N) (ρ σ α : Fin 4)
    (U : Paper.GaugeField (N*2)) :
    Paper.latticeField x U (.strength ρ σ α) =
      ∑ col : Fin 3,markGaugeFactor N (.strength x ρ σ α col) U •
        markHeldSpin N (.strength x ρ σ α col) := rfl

/-- Actual undivided marked hard-two coefficient for every fixed joint
raw source word. Importantly it uses the single full product q of all
gauge factors before the conditional integral, for its true support
and physical correlations. Each color-resolved word is material input
to the altered marked forest, not an assumed old-law coefficient. -/
theorem actual_joint_raw_marked_coefficient (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (l : List (RawPhysicalMark N)) :
    Paper.latticeIntegral β c (rawPhysicalWord N l) =
      ∫ V, fineGaugeCoefficient N β c (jointGaugeWord N l) V *
        Paper.berezin (Paper.gaussian (coarseKernel N V)*heldSpinWord N l)
          ∂Paper.gaugeMeasure N := by
  have eq : rawPhysicalWord N l = fun U=>jointGaugeWord N l U • heldSpinWord N l :=
    funext (rawPhysicalWord_eq N l)
  rw [eq]
  exact actual_markedCoefficient_integral N β hc _ _ (jointGaugeWord_continuous N l).measurable
    (fineScalar_bounded N _ (jointGaugeWord_continuous N l))

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.fieldStrength_continuous
#print axioms Step17Source.Occupied.HardTwo.fineScalar_bounded
#print axioms Step17Source.Occupied.HardTwo.latticeField_tame
#print axioms Step17Source.Occupied.HardTwo.tame_ordered_word
#print axioms Step17Source.Occupied.HardTwo.literalRenormWord_tame
#print axioms Step17Source.Occupied.HardTwo.actual_hardTwo_correlation
#print axioms Step17Source.Occupied.HardTwo.markGaugeFactor_continuous
#print axioms Step17Source.Occupied.HardTwo.jointGaugeWord_continuous
#print axioms Step17Source.Occupied.HardTwo.rawPhysicalWord_eq
#print axioms Step17Source.Occupied.HardTwo.literal_strength_components
#print axioms Step17Source.Occupied.HardTwo.actual_joint_raw_marked_coefficient
