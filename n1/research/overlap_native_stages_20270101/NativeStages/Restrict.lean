import NativeStages.Conditions

/-! The original inputs imply the staged ones without changing any data. Contact orders may even be copied verbatim. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
open IndexRoot

theorem bounded_contact {tr : Trajectory} {G : Set Label} {R S : Renormalization tr}
    {z w : NativeDelay.Scalar} (h : ContactIsLowerN G R z S w) :
    ∃ r, ∀ d, ∀ᶠ i in atTop, BridgeAt G R z S w (fun _ => r) d i := by
  obtain ⟨r,b⟩ := h
  exact ⟨r,fun _ => b.mono fun _ a A n δ M ε _ => a A n δ M ε⟩

theorem restrict_data (h : TurnData P op B X names o) : StageData P op B X names o :=
  { h with
    reflectionPositive := fun _ => h.reflectionPositive.mono fun _ g μ δ a n w _ => g μ δ a n w }

theorem restrict_open (h : TurnOpen P op B X names o) : StageOpen P op B X names o := by
  obtain ⟨r,g⟩ := bounded_contact h.contact.massive
  obtain ⟨s,b⟩ := bounded_contact h.contact.zero
  exact ⟨restrict_data h.toTurnData,h.massComparison,fun _ => r,fun _ => s,
    fun d => (g d).and (b d)⟩

theorem restrict_zero (h : TurnZero P op B X names o) : StageZero P op B X names o := by
  obtain ⟨r,g⟩ := bounded_contact h.contactZero
  exact ⟨restrict_data h.toTurnData,fun _ => r,g⟩

end NativeStages

#print axioms NativeStages.bounded_contact
#print axioms NativeStages.restrict_data
#print axioms NativeStages.restrict_open
#print axioms NativeStages.restrict_zero
