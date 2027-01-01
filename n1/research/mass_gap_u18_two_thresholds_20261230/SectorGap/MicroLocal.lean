import LatticeDag.SectorNodes
import LatticeDag.Ring

/-!
# Localizing a diagonal vacuum estimate at one fixed pair

Adapted from LatticeDag.Sectors.almost_bound. There is no regularized
kernel here. The three coefficients, two points and three shrinking
sequences are fixed before applying the mixed estimate. Only vacuum
matrix elements in the sectors have to converge.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace SectorGap.Micro

variable {T : Theory} {D : Decomposition T}

def seed (T : Theory) : Combo T := Finsupp.single [] 1

theorem seed_mem (T : Theory) : seed T ∈ cpt T := by
  exact Finsupp.single_mem_supported ℂ _ (by simp)

theorem seed_val (F : Sector T) : vec F (seed T) = F.Ω := by
  rw [seed,vec_single,one_smul]
  rfl

theorem vac_energy (h : Fields T) (k : ℕ) : T.U.energy k T.Ω = T.Ω := by
  unfold PoincareRep.energy
  induction k with
  | zero => rw [pow_zero,Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,LinearMap.add_apply,Module.End.one_apply,
      momentum_vacuum h,add_zero]

def residue (T : Theory) (V W U : T.L) (c : ℂ) (f g e : Test) : ℂ :=
  ⟪(T.Ω : T.H),(T.field V f (T.field W g T.Ω) - c • T.Ω - T.field U e T.Ω : T.U.smooth)⟫_ℂ

theorem localize (loc : Localization) (h : Fields T) (hd : Decomposes D)
    (V W U : T.L) (c : ℂ) {f g e : ℕ → Test} (hf : ∀ j, HasCompactSupport (f j))
    (hg : ∀ j, HasCompactSupport (g j)) (he : ∀ j, HasCompactSupport (e j))
    (k : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (mix : ∀ v : T.U.smooth, ∀ s > 0, ∀ᶠ j in atTop,
      ‖⟪(v : T.H),(T.field V (f j) (T.field W (g j) v) - c • v -
        T.field U (e j) v : T.U.smooth)⟫_ℂ‖ ≤
        B * (‖(T.U.energy k v : T.H)‖ * ‖(T.U.energy k v : T.H)‖) + s)
    {d : D.Λ → ℂ} (lim : ∀ᵐ a ∂D.μ,
      Tendsto (fun j => residue (D.F a).theory V W U c (f j) (g j) (e j)) atTop (𝓝 (d a))) :
    ∀ᵐ a ∂D.μ, ‖d a‖ ≤ B := by
  let Z (j) := errW V W U c (f j) (g j) (e j) (seed T)
  have hZ (j) : Z j ∈ cpt T := errW_mem (hf j) (hg j) (he j) (seed_mem T)
  have sq := average_sq h hd.average (good_fields hd) (seed_mem T)
  have key := pointwise_limit (μ := D.μ)
    (u := fun j a => ⟪(vec (D.F a) (seed T) : (D.F a).H),(vec (D.F a) (Z j) : (D.F a).H)⟫_ℂ)
    (r := d) (p := fun a => ‖(vec (D.F a) (seed T) : (D.F a).H)‖^2)
    (q := fun a => ‖(vec (D.F a) (seed T) : (D.F a).H)‖^2) hb
    (fun j => (average h hd.average (good_fields hd) (hZ j) (seed_mem T)).1)
    sq.1 sq.1 (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (lim.mono fun a ha => ha.congr fun j => by dsimp only [Z]; rw [seed_val,vec_err,seed_val]; rfl) ?_
  · filter_upwards [key,hd.operators] with a ha ho
    have n : ‖((D.F a).Ω : (D.F a).H)‖ = 1 := ho.fields.vacuum_norm
    simpa only [seed_val,n,one_pow,Real.sqrt_one,mul_one] using ha
  · intro E hE s hs
    obtain ⟨R,Re,Rf,Ri⟩ := loc T h D hd E hE
    have normR : √(∫ a in E, ‖(vec (D.F a) (seed T) : (D.F a).H)‖^2 ∂D.μ) =
        ‖(T.U.energy k (R T.Ω) : T.H)‖ := by
      rw [← Re,vac_energy h]
      have n (G : Sector T) (v : G.H) : ⟪v,v⟫_ℂ = ((‖v‖^2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have t := Ri (seed T) (seed_mem T) (seed T) (seed_mem T)
      simp only [n] at t
      rw [integral_complex_ofReal,show ⟪_,_⟫_ℂ = _ from n (whole T) (R (vec (whole T) (seed T)))] at t
      rw [← ofReal_injective t,Real.sqrt_sq (norm_nonneg _),seed_val]
    rw [normR]
    filter_upwards [mix (R T.Ω) s hs] with j bound
    rw [← Ri (Z j) (hZ j) (seed T) (seed_mem T),vec_err,seed_val]
    change ‖⟪(R T.Ω : T.H),(R (T.field V (f j) (T.field W (g j) T.Ω) -
      c • T.Ω - T.field U (e j) T.Ω) : T.H)⟫_ℂ‖ ≤ _
    rw [map_sub,map_sub,map_smul,Rf V _ (hf j),Rf W _ (hg j),Rf U _ (he j)]
    exact bound

end SectorGap.Micro

#print axioms SectorGap.Micro.seed_mem
#print axioms SectorGap.Micro.seed_val
#print axioms SectorGap.Micro.vac_energy
#print axioms SectorGap.Micro.localize
