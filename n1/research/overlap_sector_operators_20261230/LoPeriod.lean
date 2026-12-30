import LoClaim

/-!
# A maximum principle on a full turn
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzCorner
variable {T : Theory}

theorem maximum {f : ℝ → ℝ} (h : Continuous f) {d : ℝ} (p : Function.Periodic f d)
    (hd : 0 < d) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨a,_,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hd.le) h.continuousOn
  refine ⟨a,fun b => ?_⟩
  obtain ⟨u,g,e⟩ := p.exists_mem_Ico hd b 0
  rw [zero_add] at g
  rw [e]
  exact m ⟨g.1,g.2.le⟩

theorem rigid {c : ℝ → T.H} (q : Turn T c)
    (h : ∀ a, (∀ b, ‖c b‖ ^ 2 ≤ ‖c a‖ ^ 2) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → c (a+t) = c a) :
    ∀ a, c a = c 0 := by
  obtain ⟨a,m⟩ := maximum (q.1.norm.pow 2) q.2.1 (by positivity)
  let S := {b : ℝ | c b = c a}
  have clo : IsClosed S := isClosed_eq q.1 continuous_const
  have op : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    change c b = c a at hb
    obtain ⟨δ,p,e⟩ := h b (fun x => by rw [hb];exact m x)
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ,p,?_⟩
    intro x hx
    have g := e (x-b) (by simpa only [Metric.mem_ball,Real.dist_eq] using hx)
    rw [add_sub_cancel] at g
    exact g.trans hb
  have all : S = univ := IsClopen.eq_univ ⟨clo,op⟩ ⟨a,rfl⟩
  have mem : ∀ b, c b = c a := fun b => show b ∈ S from all.symm ▸ mem_univ _
  exact fun b => (mem b).trans (mem 0).symm

theorem equal {x y : T.H} (n : ‖y‖ ^ 2 = ‖x‖ ^ 2)
    (s : (⟪x,y⟫_ℂ).re = ‖x‖ ^ 2) : y = x := by
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have z := norm_sub_sq (𝕜 := ℂ) x y
  change ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x,y⟫_ℂ).re + ‖y‖ ^ 2 at z
  rw [s,n] at z
  nlinarith [norm_nonneg (x-y)]

#print axioms LorentzCorner.maximum
#print axioms LorentzCorner.rigid
#print axioms LorentzCorner.equal
end LorentzCorner
