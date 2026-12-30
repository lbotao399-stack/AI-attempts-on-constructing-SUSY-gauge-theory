import SectorGap.MicroLocal
import SectorGap.MicroMean

/-!
# Comparing two vacua at one equal-time pair

The coefficient of the identity cancels. There is no need to
identify it with the mixed two-point function. The remaining
coefficient is read by the difference of two linear functionals.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace SectorGap.Micro

variable {T : Theory} {D : Decomposition T}

open LatticeDag.Ring

def value (T : Theory) (V W : T.L) (f g : Test) : ℂ :=
  ⟪(T.Ω : T.H), (T.field V f (T.field W g T.Ω) : T.H)⟫_ℂ

theorem residue_limit (fp : FieldAtPoint) (h : Operators T) (V W U : T.L)
    (c : ℂ) {f g e : ℕ → Test} (he : ShrinksTo 0 e)
    {z : ℂ} (p : Tendsto (fun j => value T V W (f j) (g j)) atTop (𝓝 z)) :
    Tendsto (fun j => residue T V W U c (f j) (g j) (e j)) atTop
      (𝓝 (z - c - mean T U)) := by
  refine ((p.sub_const c).sub (mean_limit fp h U e he)).congr fun j => ?_
  simp only [residue,value,Submodule.coe_sub,inner_sub_right,Submodule.coe_smul,
    inner_smul_right,inner_self_eq_norm_sq_to_K,h.fields.vacuum_norm,one_pow,
    RCLike.ofReal_one,mul_one]

def At (T : Theory) (V W U : T.L) (x y : E4) (c : ℂ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ B b, IsPair T V W x y B → IsPoint T U b → ∀ v : T.U.smooth,
    ‖B v v - c * ⟪(v : T.H),(v : T.H)⟫_ℂ - b v v‖ ≤
      C * (‖(T.U.energy k v : T.H)‖ * ‖(T.U.energy k v : T.H)‖)

variable {V W U : T.L} {x y : E4} {c : ℂ} {k : ℕ} {C : ℝ} {f g e : ℕ → Test}

theorem diagonal_limit {B b : T.U.smooth → T.U.smooth → ℂ}
    (hp : IsPair T V W x y B) (hq : IsPoint T U b)
    (hf : ShrinksTo x f) (hg : ShrinksTo y g) (he : ShrinksTo 0 e)
    (v : T.U.smooth) (c : ℂ) :
    Tendsto (fun j => ⟪(v : T.H),(T.field V (f j) (T.field W (g j) v) - c • v -
      T.field U (e j) v : T.U.smooth)⟫_ℂ)
      atTop (𝓝 (B v v - c * ⟪(v : T.H),(v : T.H)⟫_ℂ - b v v)) := by
  refine (((hp f g hf hg v v).sub_const _).sub (hq e he v v)).congr fun j => ?_
  simp only [Submodule.coe_sub,inner_sub_right,Submodule.coe_smul,inner_smul_right]

theorem difference (fp : FieldAtPoint) (pc : ProductsConverge) (loc : Localization)
    (h : Operators T) (hd : Decomposes D) (time : x 0 = y 0) (ne : x ≠ y)
    (hf : ShrinksTo x f) (hg : ShrinksTo y g) (he : ShrinksTo 0 e)
    (hc : 0 ≤ C) (est : At T V W U x y c k C)
    {z : ℂ} (p : Tendsto (fun j => value T V W (f j) (g j)) atTop (𝓝 z))
    {Z : D.Λ → ℂ} (s : ∀ᵐ a ∂D.μ, Tendsto
      (fun j => value (D.F a).theory V W (f j) (g j)) atTop (𝓝 (Z a))) :
    ∀ᵐ a ∂D.μ,
      ‖Z a - z - (mean (D.F a).theory - mean T) U‖ ≤ 2*C := by
  obtain ⟨⟨B,hB⟩,⟨b,hb⟩⟩ := points fp pc h time ne V W U
  have t (v : T.U.smooth) := diagonal_limit hB hb hf hg he v c
  have m : ‖z - c - mean T U‖ ≤ C := by
    have eq := tendsto_nhds_unique (residue_limit fp h V W U c he p) (t T.Ω)
    rw [eq]
    simpa only [vac_energy h.fields,h.fields.vacuum_norm,mul_one] using est B b hB hb T.Ω
  have lim : ∀ᵐ a ∂D.μ, Tendsto
      (fun j => residue (D.F a).theory V W U c (f j) (g j) (e j)) atTop
      (𝓝 (Z a - c - mean (D.F a).theory U)) := by
    filter_upwards [s,hd.operators] with a ha ho
    exact residue_limit fp ho V W U c he ha
  have ae := localize loc h.fields hd V W U c (shrinks_cpt hf) (shrinks_cpt hg)
    (shrinks_cpt he) k hc (fun v r hr =>
      ((t v).norm.eventually_le_const ((est B b hB hb v).trans_lt (lt_add_of_pos_right _ hr)))) lim
  filter_upwards [ae] with a ha
  rw [LinearMap.sub_apply,show Z a - z - (mean (D.F a).theory U - mean T U) =
    Z a - c - mean (D.F a).theory U - (z - c - mean T U) by ring,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ha m)

end SectorGap.Micro

#print axioms SectorGap.Micro.residue_limit
#print axioms SectorGap.Micro.diagonal_limit
#print axioms SectorGap.Micro.difference
