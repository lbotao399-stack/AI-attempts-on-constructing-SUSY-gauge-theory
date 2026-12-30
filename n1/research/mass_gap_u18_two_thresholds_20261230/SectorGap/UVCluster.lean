import SectorGap.UVRank
import SectorGap.UVRate
import SectorGap.UVMean

/-!
# A sufficient short-distance test on the mixed real-time functions

Use only one displaced copy at a time. The large displacement is in
units of the short scale, and the short-scale limit is taken first.
No cluster theorem for the mixture at a fixed physical scale is needed.
-/

noncomputable section
open scoped InnerProductSpace Topology
open GoT Filter LatticeGap LatticeDag.Sectors

namespace SectorGap.UV

variable {T : Theory}

/-- An equally weighted arithmetic progression. -/
def line (n : ℕ) (hn : 0 < n) (K : ℕ) (x : E4) : Rule where
  count := n
  x i := (i.val * K) • x
  w _ := (n : ℂ)⁻¹
  total := by
    have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [h]

def state (X : Combo T) : T.H := vec (whole T) X

theorem line_price (hT : Fields T) (X : Combo T) (n : ℕ) (p : 0 < n) (K : ℕ) (x : E4) :
    price (line n p K x) X =
      ‖(n : ℂ)⁻¹ • ∑ i : Fin n, T.U.trans ((i.val * K) • x) (state X)‖ ^ 2 := by
  have hw : Fields (whole T).theory := hT
  simp only [price,Rule.act,line,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,
    vec_shift hw,Finset.smul_sum,state]
  rfl

/-- One-sided upper estimates. The polynomials X are the centred
pairs of the rank test. Each displacement has its own onset. -/
def RowBound (X : ℕ → Combo T) : Prop :=
  ∃ (x : ℕ → E4) (C : ℝ), 0 ≤ C ∧ (∀ᶠ q in atTop, ‖state (X q)‖ ^ 2 ≤ C) ∧
    ∀ ε > 0, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ᶠ q in atTop, (⟪state (X q),T.U.trans (k • x q) (state (X q))⟫_ℂ).re ≤ ε

/-- Uniform averaging over finitely many widely spaced translates.
Each bound is proved before the number of translates is increased. -/
theorem RowBound.mean (hT : Fields T) {X : ℕ → Combo T} (b : RowBound X) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ B : ℕ → Rule, ∀ᶠ q in atTop, price (B q) (X q) ≤ C / ((n : ℝ) + 1) := by
  obtain ⟨x,C,_,u,v⟩ := b
  let Z (q i : ℕ) := T.U.trans (i • x q) (state (X q))
  have diag (i : ℕ) : ∀ᶠ q in atTop, ‖Z q i‖ ^ 2 ≤ C := by
    simpa only [Z,LinearIsometryEquiv.norm_map] using u
  have cl : ∀ ε > 0, ∃ K : ℕ, ∀ i j, i + K ≤ j →
      ∀ᶠ q in atTop, (⟪Z q i,Z q j⟫_ℂ).re ≤ ε := by
    intro ε h
    obtain ⟨K,hK⟩ := v ε h
    refine ⟨K,fun i j e => ?_⟩
    have le : i ≤ j := le_trans (Nat.le_add_right _ _) e
    filter_upwards [hK (j-i) (by omega)] with q hq
    have r : Z q j = T.U.trans (i • x q) (T.U.trans ((j-i) • x q) (state (X q))) := by
      rw [← T.U.trans_add,← add_nsmul,Nat.add_sub_of_le le]
      rfl
    rw [r]
    unfold Z
    rw [LinearIsometryEquiv.inner_map_map]
    exact hq
  refine ⟨C+1,fun n => ?_⟩
  obtain ⟨K,k⟩ := sparse_mean diag cl (n+1) (Nat.succ_pos n)
  refine ⟨fun q => line (n+1) (Nat.succ_pos n) K (x q),?_⟩
  filter_upwards [k] with q hq
  rw [line_price hT]
  simpa only [Z,Nat.cast_add,Nat.cast_one] using hq

def Rung.thin {M : Mixture} {n : ℕ} (R : Rung M n) (p : ℕ → ℕ) (hp : StrictMono p) :
    Rung M n where
  d := R.d
  u := R.u
  r := R.r ∘ p
  A := R.A ∘ p
  pos q := R.pos (p q)
  small := R.small.comp hp.tendsto_atTop
  size := R.size_comp p
  m := R.m
  g := R.g
  h := R.h ∘ p
  support q := R.support (p q)
  scale q := R.scale (p q)
  zero q := R.zero (p q)
  Γ := R.Γ
  ker := R.ker

/-- An alternative supplier of the rank test. -/
def SpatialRows (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n, ∃ R : Rung (P.limit s) n,
    ∀ i, RowBound (T := (P.limit s).T) (fun q => R.residual q i)

theorem mixed_of_rows {P : Programme} (fo : P.FieldOperators) (h : SpatialRows P) :
    MixedRanks P := by
  intro s en n
  obtain ⟨R,rows⟩ := h s en n
  obtain ⟨p,hp,B,hB⟩ := choose_rate
    (Q := fun q i (J : ℕ → Rule) => price (J q) (R.residual q i))
    (fun _ _ _ => sq_nonneg _) (fun i => (rows i).mean (fo s).2)
  exact ⟨R.thin p hp,fun k i => B k i (p k),hB⟩

theorem sectors_of_rows {P : Programme} (fo : P.FieldOperators) (h : SpatialRows P) :
    LatticeDag.FieldNodes.SectorFreeLimit P :=
  mixed_to_sectors fo (mixed_of_rows fo h)

end SectorGap.UV
#print axioms SectorGap.UV.line_price
#print axioms SectorGap.UV.RowBound.mean
#print axioms SectorGap.UV.mixed_of_rows
#print axioms SectorGap.UV.sectors_of_rows
