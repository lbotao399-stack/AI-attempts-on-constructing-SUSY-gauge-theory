import ChargeLimit.ChannelJet

/-! The five named coordinates, with the third field coefficient in the divergence basis. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

abbrev Read := Fin 5 → ℂ

def pack (v w x y z : ℂ) : Read := ![v,w,x,y,z]

lemma pack_eta (r : Read) : pack (r 0) (r 1) (r 2) (r 3) (r 4) = r := by
  funext i
  fin_cases i <;> rfl

def productRule (r : Read) : ℂ := r 3 - r 2 + r 4

def build (c : Bool) (r : Read) : Jet c :=
  (⟨combine c (r 0) (r 1),combine_current c _ _⟩,
   ⟨combine c (r 2) (r 3),combine_current c _ _⟩,
   ⟨productRule r • force c,
     closed_iff.mpr ⟨scalar_current _ _,scalar_closed _ _⟩⟩)

def extract (c : Bool) (P Q R : Kernel) : Read :=
  pack (fstCoeff c P) (sndCoeff c P) (fstCoeff c Q) (sndCoeff c Q)
    (coefficient c R - (sndCoeff c Q - fstCoeff c Q))

def recover (c : Bool) (J : Jet c) : Read := extract c J.1.val J.2.1.val J.2.2.val

lemma recover_build (c : Bool) (r : Read) : recover c (build c r) = r := by
  simp only [recover,build,extract,fst_combine,snd_combine,coefficient_force,productRule,
    add_sub_cancel_left,pack_eta]

lemma product_extract (c : Bool) (P Q R : Kernel) :
    productRule (extract c P Q R) = coefficient c R := by
  change sndCoeff c Q - fstCoeff c Q +
    (coefficient c R - (sndCoeff c Q - fstCoeff c Q)) = _
  abel

lemma build_recover (c : Bool) (J : Jet c) : build c (recover c J) = J := by
  rcases J with ⟨⟨P,hP⟩,⟨Q,hQ⟩,⟨R,hR⟩⟩
  obtain ⟨hu,hc⟩ := closed_iff.mp hR
  refine Prod.ext (Subtype.ext (current_expand hP)) (Prod.ext
    (Subtype.ext (current_expand hQ)) (Subtype.ext ?_))
  change productRule (extract c P Q R) • force c = R
  rw [product_extract,← canonical hu hc]

end ChargeLimit.Channel
