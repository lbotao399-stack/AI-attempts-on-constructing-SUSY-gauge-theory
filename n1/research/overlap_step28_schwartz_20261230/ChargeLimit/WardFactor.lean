import ChargeLimit.WardSeparate

/-! Each two-letter analytic probe is itself a separated
product. The full inverse Jacobian and phase can be assigned
to the later factor. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

variable {r : ℝ}
def singleBack (ε r : ℝ) (j : Fin 2) (y : X) :=
  unmove ε r (fun _ => y) j

def singleMove (ε r : ℝ) (j : Fin 2) (x : X) :=
  move ε r (fun _ => x) j

lemma single_inverse (ε : ℝ) (hr : r ≠ 0) (j : Fin 2) (y : X) :
    singleMove ε r j (singleBack ε r j y) = y :=
  congrFun (move_unmove ε hr (fun _ => y)) j

lemma back_smooth (ε r : ℝ) (j : Fin 2) : ContDiff ℝ ∞ (singleBack ε r j) :=
  (contDiff_apply ℝ X j).comp ((unmove_smooth 2 ε r).comp
    (contDiff_pi.mpr fun _ => contDiff_id))

def factorFn (ε r : ℝ) (j : Fin 2) (c : ℂ) (f : Test) (y : X) :=
  c * f (singleBack ε r j y)

lemma factor_compact (ε : ℝ) (hr : r ≠ 0) (j : Fin 2) (c : ℂ)
    (hf : HasCompactSupport (⇑f)) : HasCompactSupport (factorFn ε r j c f) := by
  have hc : Continuous (singleMove ε r j) :=
    (continuous_apply j).comp ((move_cont 2 ε r).comp (continuous_pi fun _ => continuous_id))
  apply (hf.isCompact.image hc).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hf.isCompact.image hc).isClosed
  intro y hy
  refine ⟨_,subset_tsupport _ ?_,single_inverse ε hr j y⟩
  intro hz
  exact hy (by simp only [factorFn,hz,mul_zero])

def factorTest (ε : ℝ) (hr : r ≠ 0) (j : Fin 2) (c : ℂ) (hf : HasCompactSupport (⇑f)) : Test :=
  (factor_compact ε hr j c hf).toSchwartzMap
    (contDiff_const.mul (f.smooth'.comp (back_smooth ε r j)))

structure Split (q : 𝓢(Points 2,ℂ)) where
  plane : ℝ
  later : Test
  earlier : Test
  late : Late plane later
  early : Early plane earlier
  product_eq : q = packetTest (twoSlots later earlier)

def splitProbe (u : Input 2) (m n : ℕ) : Split (u.probe m n) := by
  let c := (jac 2 (u.slope m n) : ℂ) / u.phase
  let F := factorTest (node m) (u.slope_ne m n) 0 c (u.compact 0)
  let G := factorTest (node m) (u.slope_ne m n) 1 1 (u.compact 1)
  have he : u.probe m n = packetTest (twoSlots F G) := by
    ext y
    change u.integrand m n y = packet (twoSlots F G) y
    rw [Input.integrand,packet,packet,Fin.prod_univ_two,Fin.prod_univ_two]
    let x := unmove (node m) (u.slope m n) y
    change (jac 2 (u.slope m n):ℂ) * (u.tests 0 (x 0) * u.tests 1 (x 1)) / u.phase =
      c * u.tests 0 (x 0) * (1 * u.tests 1 (x 1))
    unfold c
    ring
  have hh : ∃ t, Late t F ∧ Early t G :=
    separate (f:=F) (g:=G)
      (factor_compact (node m) (u.slope_ne m n) 0 c (u.compact 0))
      (factor_compact (node m) (u.slope_ne m n) 1 1 (u.compact 1))
      (he ▸ u.ordered m n)
  exact ⟨hh.choose,F,G,hh.choose_spec.1,hh.choose_spec.2,he⟩

end ChargeLimit.LatticeWard
