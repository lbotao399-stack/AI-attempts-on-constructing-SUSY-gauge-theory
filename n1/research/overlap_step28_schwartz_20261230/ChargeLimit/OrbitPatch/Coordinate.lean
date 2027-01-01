import ChargeLimit.OrbitPatch.Source

/-! Uniform read and write bounds in the actual product Haar chart. The constants depend only on the single-link maps. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}
open Minor (fermionic bosonic)
open LocalHaar (Space put get)
open Fluctuation (pf)
variable {A : Room c} {D : ℕ} {X : Space (Edge N)} {H : NearRay.Disk}
  {B : LocalHaar.Window}

structure Window where
  base : LocalHaar.Window
  width : ℝ
  pos : 0 < width
  small : width ≤ base.d
  C : ℝ
  good : 0 < C
  K : ℝ
  lip : 0 < K
  read : ∀ {N : ℕ+} {X : Space (Edge N)}, ‖X‖ ≤ base.a → dist (put X) 1 < width →
    ‖X‖ ≤ C * dist (put X) 1
  write : ∀ {N : ℕ+} {X Y : Space (Edge N)}, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
    dist (put X) (put Y) ≤ K * ‖X-Y‖

lemma read (P : Chart.Coordinates.Patch 1)
    (hx : ‖X‖ ≤ B.a) (hy : dist (put X) 1 < P.width) :
    ‖X‖ ≤ P.C * dist (put X) 1 := by
  obtain ⟨_,_,he,_⟩ := B.law_on (Edge N)
  have h := he X (mem_closedBall_zero_iff.mpr hx)
  have hp := P.large
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ P.C * dist (put X) 1)).mpr fun e => ?_
  have ht : chord (put X e) ≤ dist (put X) 1 := by
    rw [← id_dist]
    exact dist_le_pi_dist (put X) 1 e
  rw [← congrFun h e]
  exact (P.read _ (ht.trans_lt hy)).2.2.trans (mul_le_mul_of_nonneg_left ht hp.le)

theorem window : Nonempty Window := by
  obtain ⟨B⟩ := LocalHaar.uniform
  obtain ⟨P⟩ := Chart.Coordinates.patch zero_lt_one
  obtain ⟨K,hK,h⟩ := Chart.Coordinates.bounded 1
  refine ⟨⟨B,min P.width B.d,lt_min P.pos B.core,min_le_right _ _,P.C,P.large,K,hK,?_,?_⟩⟩
  · intro N X hx hd
    exact read P hx (hd.trans_le (min_le_left _ _))
  intro N X Y hx hy
  refine (dist_pi_le_iff (by positivity)).mpr fun e => ?_
  change dist (Chart.link (X e)).val (Chart.link (Y e)).val ≤ _
  rw [dist_eq_norm]
  exact (h _ _ ((norm_le_pi_norm X e).trans hx) ((norm_le_pi_norm Y e).trans hy)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (X-Y) e) hK.le)

end ChargeLimit.OrbitPatch
