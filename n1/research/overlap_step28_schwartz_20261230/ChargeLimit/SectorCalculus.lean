import ChargeLimit.SectorDetect
import ChargeLimit.SectorProjector

/-! An exact functional calculus on the degree filtration. Composition
is pointwise multiplication of the functions on the integer sectors.
In particular the maps for disjoint sectors are orthogonal idempotents
in the algebraic sense. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
variable {A : Grassmann N} {E : Type} [AddCommGroup E] [Module ℂ E]

theorem Degree.ext_on (ha : Degree (2*k) A) (F G : Grassmann N →ₗ[ℂ] E)
    (he : ∀ (q : ℤ) (Y : Grassmann N), |q| ≤ 2*(k:ℤ) → Homogeneous q Y →
      F (average N Y) = G (average N Y)) : F A = G A := by
  by_contra hn
  let H := (F-G).comp (average N)
  have hh : H (wick N (-1) A) ≠ 0 := by
    change (F-G) (average N (wick N (-1) A)) ≠ 0
    rw [← wick_one,wick_right,LinearMap.sub_apply]
    exact sub_ne_zero.mpr hn
  obtain ⟨q,Y,hq,hY,hF⟩ := (ha.contracted (-1)).detect H hh
  exact hF (sub_eq_zero.mpr (he q Y (by exact_mod_cast hq) hY))

theorem calculus_mul (ha : Degree (2*k) A) (f g : ℂ → ℂ) :
    calculus N k f (calculus N k g A) = calculus N k (fun q => f q * g q) A := by
  apply ha.ext_on ((calculus N k f).comp (calculus N k g)) (calculus N k (fun q => f q*g q))
  intro q Y hq hY
  rw [LinearMap.comp_apply,calculus_charged hY hq,map_smul,calculus_charged hY hq,
    calculus_charged hY hq,smul_smul,mul_comm]

theorem calculus_one (ha : Degree (2*k) A) : calculus N k (fun _ => 1) A = A := by
  apply ha.ext_on (calculus N k (fun _ => 1)) LinearMap.id
  intro q Y hq hY
  rw [calculus_charged hY hq,one_smul,LinearMap.id_apply]

theorem calculus_angle (ha : Degree (2*k) A) (t : ℝ) :
    calculus N k (phase t) A = action N t A := by
  apply ha.ext_on _ _
  intro q Y hq hY
  rw [calculus_charged hY hq,action_charged hY]

theorem calculus_sector (ha : Degree (2*k) A) {j : ℤ} (hj : |j| ≤ 2*(k:ℤ)) :
    calculus N k (pick j) A = projector N k j A := by
  apply ha.ext_on _ _
  intro q Y hq hY
  rw [calculus_charged hY hq,projector_charged hY hj hq]

end ChargeLimit.Sector
