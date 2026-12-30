import LoPeak
import LoContinuity
import LoPeriod

/-!
# Norm periodicity propagates a constant projected analytic orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzCorner
namespace LorentzGerm
variable {T : Theory}

theorem constant {c : ℝ → T.H} (q : Disc T c) : ∀ a, c a = c 0 := by
  have d := continuous_disc q
  obtain ⟨a,m⟩ := maximum d.norm q.1 (by positivity)
  let S := {b : ℝ | c b = c a}
  have clo : IsClosed S := isClosed_eq d continuous_const
  have op : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    change c b = c a at hb
    obtain ⟨δ,p,e⟩ := (peak q b (fun x => by rw [hb];exact m x)).2
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ,p,?_⟩
    intro x hx
    have g := e (x-b) (by simpa only [Metric.mem_ball,Real.dist_eq] using hx)
    rw [add_sub_cancel] at g
    exact g.trans hb
  have all : S = univ := IsClopen.eq_univ ⟨clo,op⟩ ⟨a,rfl⟩
  have mem : ∀ b, c b = c a := fun b => show b ∈ S from all.symm ▸ mem_univ _
  exact fun b => (mem b).trans (mem 0).symm

theorem disc : DiscClaim := by
  intro T c q
  have e := constant q
  refine ⟨e,?_,(peak q 0 (fun b => by rw [e b])).1⟩
  intro h
  rw [e] at h
  have d : (2:ℂ) • c 0 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp d).resolve_left (by norm_num)

#print axioms LorentzGerm.constant
#print axioms LorentzGerm.disc
end LorentzGerm
