import ExactContacts.EvenResponse

/-!
# Rank, gap and projection estimates without probe capture

Use the six and two trial subspaces of WideCount. The spacing
restriction in that argument enters only to recover captures.
The orthogonal complement and the rank do not need that step.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

theorem EvenTime.rank (g : EvenTime s B n) (d : Band U B)
    (q : U ∈ patch (XuGap.MagneticGrid.reference s.ε n) ((n:ℝ)⁻¹^4)) :
    finrank ℂ (occupied d.F) + 4 = finrank ℂ (physicalPlus n) ∧
    (∀ u ∈ (physicalPlus n)ᗮ, s.ε/(96*(n:ℝ)) * ‖u‖ ≤ ‖u - onFields d.F u‖) := by
  have e := s.shift.1
  have h : s.ε ≤ 1 := le_trans s.shift.2.1 (by norm_num)
  obtain ⟨six,two,η,hη,sep,up,lo⟩ := word_trials e g.late g.even d.width
  have diff := occupied_difference d s.hD.le s.words s.hC.le s.edges ⟨e.le,h⟩ q
  obtain ⟨pos,price⟩ := settled_price s.hC.le s.hD.le e sep g.cost
  have small := s.shift.2.2.2.1
  obtain ⟨cost,half,low⟩ := trial_margins pos hη price small
  obtain ⟨lp,lm⟩ := direct_trials diff up lo
  have hsum := add_nonneg pos hη
  obtain ⟨hp,hm⟩ := complement_both g.orbit g.even cost diff six two hsum low lp lm
  have count := base_rank d six two hsum half low lp hp hm lm
  obtain ⟨_,_,self,_⟩ := band_graph d
  have stay (u : Fields n) : ‖onFields d.F u - onFields d.F u‖ ≤ 0*‖u‖ := by simp
  rw [←zero_add (distancePrice B s.C s.D s.ε n + η)] at price
  have res := g.response d.F d.width (band_moved d s.hD.le s.words q)
  exact ⟨count,shifted_lower self stay lp lm price hsum s.shift hm res⟩

theorem EvenTime.control (g : EvenTime s B n) (d : Band U B)
    (q : U ∈ patch (XuGap.MagneticGrid.reference s.ε n) ((n:ℝ)⁻¹^4)) :
    ColumnControl s |2*B+s.D| d.F ∧
    finrank ℂ (occupied d.F) + 4 = 6*n^4 ∧
    Function.Injective (plusRead (physicalPlus n) (occupied d.F)) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have e := s.shift.1
  have hd : 0 < s.ε/(96*(n:ℝ)) := by positivity
  have hd' : s.ε/(96*(n:ℝ)) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hn,s.shift.2.1])
  have proj := (band_graph d).1
  obtain ⟨count,lift⟩ := g.rank d q
  have b (w) (hw : w ∈ (physicalPlus n)ᗮ) :
      s.ε/(96*(n:ℝ)) * ‖w‖ ≤ ‖(occupied d.F)ᗮ.orthogonalProjection w‖ := by
    rw [occupied_complement_norm d.F proj]
    exact lift w hw
  have four := four_missing _ _ hd hd' b count
  have f : s.ε/(192*n) ≤ s.ε/(96*n) := by gcongr; norm_num
  have z : ∀ u ∈ (missing d.F)ᗮ ⊓ physicalPlus n, s.ε/(192*n)*‖u‖ ≤ ‖onFields d.F u‖ := by
    intro u hu
    rw [←proj,← show s.ε/(96*(n:ℝ))/2 = s.ε/(192*n) by ring]
    exact reduced_lower _ _ hd hd' b u hu
  have hc : 0 < s.ε/(192*n) := by positivity
  have w := full_floor proj hc.le z
    (fun y hy => (mul_le_mul_of_nonneg_right f (norm_nonneg y)).trans (lift y hy))
  rw [physicalPlus_rank] at count
  exact ⟨⟨g.eight,abs_nonneg _,⟨d.width,band_moved d s.hD.le s.words q⟩,
    exact_kernel proj hc w,four,fun _ hu => graph_partner d hu,w⟩,count,
    read_injective _ _ hd hd' b⟩

end ExactContacts.Marked
