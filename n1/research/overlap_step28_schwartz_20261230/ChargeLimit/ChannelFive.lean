import ChargeLimit.ChannelEquiv
import ChargeLimit.ChannelContract

/-! A presentation on Bianchi test fields, with uniqueness of the five coordinates before choosing a representative. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {P Q R : Kernel}

def matchesJet (c : Bool) (P Q R : Kernel) (r : Read) : Prop :=
  combine c (r 0) (r 1) = P ∧ combine c (r 2) (r 3) = Q ∧
  Equivalent R (productRule r • force c)

def represent (hp : Current c P) (hq : Current c Q) (hr : Weak c R) : Jet c :=
  (⟨P,hp⟩,⟨Q,hq⟩,⟨trim R,closed_iff.mpr ⟨(weak_iff.mp hr).2,trim_closed R⟩⟩)

theorem matches_iff (hp : Current c P) (hq : Current c Q) (hr : Weak c R) (r : Read) :
    matchesJet c P Q R r ↔ build c r = represent hp hq hr := by
  rw [matchesJet,quotient hr.skew (scalar_current _ _).skew,(scalar_closed _ _).trim]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃.symm))
  intro h
  exact ⟨congrArg (fun j : Jet c => j.1.val) h,congrArg (fun j : Jet c => j.2.1.val) h,
    congrArg (fun j : Jet c => j.2.2.val) h.symm⟩

theorem unique_readings (hp : Current c P) (hq : Current c Q) (hr : Weak c R) :
    ∃! r : Read, matchesJet c P Q R r := by
  simp_rw [matches_iff hp hq hr]
  let J := represent hp hq hr
  refine ⟨recover c J,build_recover c J,fun r he => ?_⟩
  exact (readings c).injective (he.trans (build_recover c J).symm)

theorem five {X : Bare} {U : Color.Colored}
    (hx : Lowest c X) (hi : ∀ r s, X r s * proj (!c) = X r s)
    (hp : Current c P) (hq : Current c Q) (hr : Weak c R) (hu : Color.Admissible U) :
    X = 0 ∧ U = 0 ∧ ∃! r : Read, matchesJet c P Q R r :=
  ⟨hx.wrong hi,Color.colored_zero hu,unique_readings hp hq hr⟩

end ChargeLimit.Channel
