import ChargeLimit.WedgeRegions
import ChargeLimit.WordDistribution
import ChargeLimit.Locality

/-! Reversing a list of pairwise spacelike insertions costs only
a sign, for every vector in the common invariant domain. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Wedge
open Physical Ordered Tubes
variable {k : ℕ} {T : QuantumTheory}

def apart (d e : Paper.Field × Test) : Prop :=
  ∀ x ∈ tsupport d.2, ∀ y ∈ tsupport e.2, lorentzForm (x-y) (x-y) < 0

lemma rev_tuple (l : Fin k → Paper.Field) (f : Fin k → Test) :
    tuple (rev l) (rev f) = (tuple l f).reverse := by
  apply List.ext_getElem
  · simp [tuple]
  intro i hi hj
  simp [List.getElem_reverse,tuple,rev,Fin.rev]
  constructor <;> congr 1 <;> apply Fin.ext <;> simp <;> omega

lemma across (V : Kinematics T) (d : Paper.Field × Test) (w : Word)
    (h : ∀ e ∈ w, apart d e) :
    ∃ p, Swap p (parity d.1) (product T w) (T.field d.1 d.2) := by
  induction w with
  | nil => exact ⟨false,Swap.one _ _⟩
  | cons e w ih =>
    obtain ⟨p,hp⟩ := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    have he : Swap (parity d.1) (parity e.1) (T.field d.1 d.2) (T.field e.1 e.2) := by
      apply LinearMap.ext
      intro u
      have hc := V.local_ d.1 e.1 d.2 e.2 (h e (List.mem_cons_self ..)) u
      cases d with
      | mk l f =>
        cases e with
        | mk m g =>
          cases l <;> cases m <;> simpa [Module.End.mul_apply,Paper.Field.fermionic,parity,sign]
            using hc
    exact ⟨_,he.symm.mul hp⟩

theorem reverse_product (V : Kinematics T) {w : Word} (h : w.Pairwise apart) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ product T w = z • product T w.reverse := by
  induction w with
  | nil => exact ⟨1,norm_one,by simp⟩
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := List.pairwise_cons.mp h
    obtain ⟨z,hz,he⟩ := ih hw
    obtain ⟨p,hp⟩ := across V d w.reverse (fun e h => hd _ (List.mem_reverse.mp h))
    refine ⟨z * sign (parity d.1 && p),?_,?_⟩
    · rw [norm_mul,hz,one_mul]
      unfold sign
      split <;> simp
    rw [List.reverse_cons,product_append,product,product,product,mul_one,he,
      mul_smul_comm,hp.symm,smul_smul]

lemma reading_reverse (W : SectorBase T) (x : T.H)
    (l : Fin k → Paper.Field) (f : Fin k → Test)
    (h : ∀ i j, i < j → ∀ u ∈ tsupport (f i), ∀ v ∈ tsupport (f j),
      lorentzForm (u-v) (u-v) < 0) :
    ‖reading W x (tuple l f)‖ = ‖reading W x (tuple (rev l) (rev f))‖ := by
  have hw : (tuple l f).Pairwise apart := List.pairwise_ofFn.mpr (fun i j => h i j)
  obtain ⟨z,hz,he⟩ := reverse_product (kinBase W) hw
  rw [rev_tuple,reading,vec,he,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,
    norm_mul,hz,one_mul]
  rfl

end ChargeLimit.Wedge
