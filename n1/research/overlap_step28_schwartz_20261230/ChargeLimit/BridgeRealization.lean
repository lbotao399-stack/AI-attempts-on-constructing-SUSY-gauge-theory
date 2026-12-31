import ChargeLimit.BridgeElementary
import ChargeLimit.BridgeAlgebra
import ChargeLimit.BridgeVacuum

/-! Supply all the clauses of the article's supersymmetry
record on the cyclic domain and identify the two actions
there with the closed Euclidean variations. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
variable {C : Carrier G} {V : Evolution C S} {A : Rows V.flow} {Ω : UnitEnd V.flow}
namespace Placement
variable (e : Placement W V A Ω) (ha : Reflected A)
variable (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable (h : SingleFlux S C V A Ω q z y) (c : conserved T z y)

variable {B : TestFamily} (d : WordCore W) (hn : Gaps.NoChiralFlux G q)
variable (hw : w ≠ 0) (hl : FiniteSingle (kinBase W) z y w)
include e ha b p h d hn hw hl c

theorem charges :
    ∃ a : Supersymmetry T, a.z = z ∧ a.y = y ∧ a.w = w ∧ ∀ v : T.domain,
      Gaps.Joint C q (e.map v) (fun o i => e.map (cond o (a.Q i v) (a.Qstar i v))) := by
  obtain ⟨⟨Q,R⟩,a,_⟩ := (Cells.charge_criterion W d c).mpr (e.trace ha b p h c)
  have hb : BilinearLaw c w := CompactBilinear.extend d
    ((single_eq (kinBase W) c w).mpr ((finite_single_iff (kinBase W) c w).mp hl))
  let s : Supersymmetry T := {
    Q := Q
    Qstar := R
    adjoint := a.adjoint
    algebra := e.algebra ha b p h c a d
    algebra_zero := e.algebra_zero ha b p h c a d hn
    vacuum := a.vacuum
    covariant := a.weyl d
    z := z
    y := y
    conserved := c
    charge := a.charge
    w := w
    w_ne := hw
    transformation := a.transformation W.tempered hb
  }
  exact ⟨s,rfl,rfl,rfl,e.joint ha b p h c a d⟩

omit e hw hl c in
theorem data (hf : First A Ω B z y w)
    (he : vacuumNumber (kinBase W) = (A.data Ω.ends).moment) :
    WardData (kinBase W) z y w := by
  obtain ⟨e⟩ := place ha W he
  let c := (divergence_iff d).mp (hf.divergence ha W he)
  obtain ⟨a,ha',hb',hw',_⟩ := e.charges ha b p h c d hn hf.nonzero (hf.bilinear ha W he)
  simpa only [ha',hb',hw'] using target_tests d a

end Placement

variable (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable (ha : Reflected A) (h : SingleFlux S C V A Ω q z y)
variable (hn : Gaps.NoChiralFlux G q) {B : TestFamily} (hf : First A Ω B z y w)
include b p ha h hn hf

theorem ward (hm : LocalMoments (A.data Ω.ends).moment) :
    Ward.Tests (A.data Ω.ends).moment z y w := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert hm.fields.positive
  let W := R.prior hm.invariant Z hm.fields
  have he : vacuumNumber (kinBase W) = (A.data Ω.ends).moment :=
    funext fun l => R.moment hm.invariant Z _ l
  have hw := Placement.data ha b p h (R.canonical hm.invariant Z hm.fields) hn hf he
  rw [← he]
  exact (Ward.core (R.canonical hm.invariant Z hm.fields)).mpr hw

theorem complete (hm : LocalMoments (A.data Ω.ends).moment) (F : TestFamily) :
    WardLimits A Ω F z y w :=
  (ha.ward_iff Ω).mpr ((ward b p ha h hn hf hm).counted F)

end ChargeLimit.Heat.Bridge
