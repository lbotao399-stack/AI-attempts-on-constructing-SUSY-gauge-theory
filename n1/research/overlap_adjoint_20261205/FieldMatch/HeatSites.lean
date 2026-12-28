import HeatWord

/-!
# Shrinking regularizations preserve the exact spatial radius of the two sites
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open Continuum (basis space)
variable {ρ r R a : ℝ} {x : Spacetime} {w : Momentum}

theorem heat_inside (hx : |x 0| + ‖space x‖ ≤ ρ) (hr : ρ+r < R) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ r → ∀ u : ℝ, siteTest j u ≠ 0 →
      x + t • basis 0 + u • basis 0 ∈ diamond 0 R := by
  have h : Tendsto (fun j : ℕ => innerTime.rOut / 2^j) atTop (𝓝 (0:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=innerTime.rOut)).mul
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop)
  filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr hr))] with j hj
  intro t ht u hu
  have hs := timeBump_support innerTime j (show u ∈ Function.support ⇑(siteTest j) from hu)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have z : space (basis 0) = 0 := by
    ext i
    change (basis 0) i.succ = 0
    simp [basis]
  simp only [diamond,mem_setOf_eq,Pi.zero_apply,sub_zero,map_zero,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,map_add,map_smul,z,smul_zero,add_zero]
  rw [show basis 0 0 = 1 by simp [basis],mul_one,mul_one]
  change innerTime.rOut / 2^j < R-(ρ+r) at hj
  linarith [abs_add_le (x 0) t,abs_add_le (x 0+t) u]

theorem heat_position (hw : w 0 = 0) (hu : ‖w‖ = 1) (ha : 0 < a) (i : Bool) :
    |sitePosition w a i 0| + ‖space (sitePosition w a i)‖ ≤ a/2 := by
  have hs : ‖space (coordinates w)‖ = 1 := by
    rw [← hu,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_succ (n:=3),hw,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rfl
  have hx : (coordinates w) 0 = 0 := hw
  cases i <;> simp [sitePosition,map_smul,map_neg,hx,hs,norm_smul,Real.norm_of_nonneg
    (half_pos ha).le]

theorem heat_site (P : PointFamily m Λ) (q : Charges g P.grade)
    (a : Λ) (hx : |x 0| + ‖space x‖ ≤ ρ) :
    heatField P q (P.parity a) ρ (fun d => (m.tr d).orbit ((P.point a).block d) x) := by
  let W := fun j => siteRead g q.positive (P.point a) j x
  have k : wholeBounds s W (P.point a).cost (P.point a).order :=
    ⟨(P.point a).nonneg,fun _ hd => ⟨(site_cut_limit g q.positive (P.point a) hd x).cauchySeq,
      fun j => (site_single_bound g q.positive (P.point a) hd x j).trans ((P.point a).bound hd)⟩⟩
  have loc := heat_words (P:=P) (q:=q) (p:=P.parity a) (ρ:=ρ) k (by
    intro r R _ hr
    filter_upwards [heat_inside hx hr] with j hj
    intro t ht
    unfold W
    rw [heat_site_translate]
    exact LinePoly.read a _ _ (hj t ht))
  obtain ⟨A,hA,h⟩ := loc
  exact ⟨A,fun _ hd => (site_cut_value g q.positive (P.point a) hd x).symm.trans (hA _ hd),h⟩

theorem heat_ordered (loc : P.Local g q.positive hookTests) (hw : w 0 = 0)
    (hu : ‖w‖ = 1) (ha : 0 < a) (b c : Λ) :
    ∃ V : ℝ → H →L[ℂ] H, heatField P q (xor (P.parity b) (P.parity c)) (a/2) V ∧
      ∀ d : ℝ, 0 < d → Tendsto (fun j => cutAt s d (orderedWord g q.positive P b c w a j))
        atTop (𝓝 (V d)) := by
  obtain ⟨k,hk⟩ := rayFloor_small ha
  obtain ⟨n,h⟩ := inward_order g q.positive loc hw hu ![c,b,c,b]
  obtain ⟨M,hM⟩ := h k
  let W j := orderedWord g q.positive P b c w a (k+j)
  have hW : wholeBounds s W M n := hM 0 a hk
  let V := fun d => limUnder atTop (fun j => cutAt s d (W j))
  refine ⟨V,heat_words hW ?_,fun d hd => ?_⟩
  · intro r R _ hr
    have shift : Tendsto (fun j : ℕ => k+j) atTop atTop := by
      simpa only [add_comm] using tendsto_add_atTop_nat k
    filter_upwards [shift.eventually (heat_inside (heat_position hw hu ha false) hr),
      shift.eventually (heat_inside (heat_position hw hu ha true) hr)] with j hj hg
    intro t ht
    unfold W orderedWord
    rw [heat_translate,heat_site_translate,heat_site_translate]
    exact .prod (.read b _ _ (hj t ht)) (.read c _ _ (hg t ht))
  have l : Tendsto (fun j => cutAt s d (W j)) atTop (𝓝 (V d)) := cauchy_lim (hW.2 d hd).1
  exact (tendsto_add_atTop_iff_nat k).mp (by simpa only [W,add_comm] using l)

#print axioms XuGap.EnergyUnits.heat_inside
#print axioms XuGap.EnergyUnits.heat_position
#print axioms XuGap.EnergyUnits.heat_site
#print axioms XuGap.EnergyUnits.heat_ordered

end EnergyUnits
end XuGap
