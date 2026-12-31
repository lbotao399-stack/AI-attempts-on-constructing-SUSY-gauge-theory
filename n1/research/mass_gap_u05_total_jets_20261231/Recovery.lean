import TotalJets.Homotopy
import TotalJets.Profiles
import TotalJets.Prescriptions
import TotalJets.Sections
import LatticeGap.Checks.Bilinear

/-! # A retraction on all positive gluino degrees at every cutoff -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! Classical integration by parts gives a linear decoder of the raw coefficient data. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}
variable {b : Raw →ₗ[ℂ] Label}


def Represents (b : Raw →ₗ[ℂ] Label) : Prop :=
  ∀ (P : Raw) (V : Label), V.val = classicalZero.mkQ P → b P = V

theorem retraction : ∃ b, Represents b := by
  obtain ⟨q,hq⟩ := Submodule.exists_isCompl labels
  refine ⟨(Submodule.linearProjOfIsCompl _ q hq) ∘ₗ classicalZero.mkQ,?_⟩
  intro P V e
  rw [LinearMap.comp_apply,← e]
  exact Submodule.linearProjOfIsCompl_apply_left hq V

/-- Each test-function derivative contributes one minus sign. -/
def reverseD : List (Fin 4) → Module.End ℂ Label
  | [] => LinearMap.id
  | a::l => -(derivLabel a ∘ₗ reverseD l)

theorem reverseD_cons (a : Fin 4) (γ : List (Fin 4)) (V : Label) :
    reverseD (a::γ) V = -derivLabel a (reverseD γ V) := by rw [reverseD]; rfl

theorem reverseD_perm {δ : List (Fin 4)} (h : γ.Perm δ) (V : Label) :
    reverseD γ V = reverseD δ V := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [reverseD_cons,reverseD_cons,ih]
  | swap a c l => simp only [reverseD_cons,map_neg,neg_neg]; exact deriv_comm _ _ _
  | trans _ _ h h' => exact h.trans h'

theorem reverseD_put (μ : Fin 4) (γ : List (Fin 4)) (V : Label) :
    reverseD (put μ γ) V = -D μ (reverseD γ V) := by
  have e : (put μ γ).Perm ((μ-1)::γ) := List.perm_orderedInsert (· ≤ ·) (μ-1) γ
  rw [reverseD_perm e,reverseD_cons]
  rfl

abbrev Coefficients := List (Fin 4) →₀ Raw

def decode (b : Raw →ₗ[ℂ] Label) : Coefficients →ₗ[ℂ] Label :=
  Finsupp.lsum ℂ (fun γ => reverseD γ ∘ₗ b)

theorem decode_single (b : Raw →ₗ[ℂ] Label) (γ : List (Fin 4)) (P : Raw) :
    decode b (Finsupp.single γ P) = reverseD γ (b P) := by
  rw [decode,Finsupp.lsum_single]
  rfl

theorem decode_embed (b : Raw →ₗ[ℂ] Label) (μ : Fin 4) (c : Coefficients) :
    decode b (c.embDomain (put μ)) = -D μ (decode b c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hc =>
    rw [Finsupp.embDomain_add,map_add,ha,hc,map_add,map_add,neg_add]
  | single γ P => rw [Finsupp.embDomain_single,decode_single,decode_single,reverseD_put]

theorem decode_S (b : Raw →ₗ[ℂ] Label) (μ : Fin 4) (F : Fam) (i N : ℕ) :
    decode b (S μ F i N) = D μ (decode b (F i N)) := by
  change decode b ((-1:ℂ) • (F i N).embDomain (put μ)) = _
  rw [map_smul,neg_one_smul,decode_embed,neg_neg]

/-! A commuting error is determined on all labels by its restriction to the complements. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}
variable {b : Raw →ₗ[ℂ] Label}


def Intertwines (G : Module.End ℂ Label) : Prop :=
  ∀ μ V, G (D μ V) = D μ (G V)

theorem closed_zero {G : Module.End ℂ Label} (sp : Splits q) (c : Intertwines G)
    (h : ∀ n, ∀ V ∈ Label.dim (n+2), q n V = 0 → G V = 0) : ∀ V, G V = 0 := by
  have all : ∀ n, ∀ V ∈ Label.dim (n+1), G V = 0 := by
    intro n
    induction n with
    | zero =>
      intro V hV
      rw [low_zero hV (by decide),map_zero]
    | succ n ih =>
      intro V hV
      obtain ⟨d,z⟩ := (sp n).part hV
      have a := h n _ d z
      rw [map_sub,sub_eq_zero] at a
      rw [a]
      obtain ⟨W,hW,U,hU,e⟩ := in_cover.mp ((sp n).onto V)
      rw [← e,map_add,ih W hW,zero_add,divD_apply,map_sum]
      refine Finset.sum_eq_zero fun μ _ => ?_
      rw [c μ,ih _ (OneMap.dim_mono (Nat.le_succ n) (mem_vec.mp hU μ)),map_zero]
  intro V
  obtain ⟨n,hV⟩ := OneMap.exists_dim V
  exact all n V (OneMap.dim_mono (Nat.le_succ n) hV)

def collapse (R : Renormalization tr) (b : Raw →ₗ[ℂ] Label) (i N : ℕ) :
    Module.End ℂ Label := decode b ∘ₗ R.ren i N

theorem collapse_apply (R : Renormalization tr) (b : Raw →ₗ[ℂ] Label) (i N : ℕ) (V : Label) :
    collapse R b i N V = decode b (fam R V i N) := rfl

theorem Compatible.collapse (c : Compatible R) (b : Raw →ₗ[ℂ] Label) (i N : ℕ) :
    Intertwines (TotalJets.collapse R b i N) := by
  intro μ V
  rw [collapse_apply,collapse_apply,c,decode_S]

theorem decoded_errors (c : Compatible R) (b : Raw →ₗ[ℂ] Label) (i N : ℕ) :
    Intertwines (collapse R b i N - (LinearMap.id - Z)) := by
  intro μ V
  simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub,(c.collapse b i N) μ,Z_D]

/-! At every cutoff the integrated raw coefficients recover the entire positive-gluino component. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}
variable {b : Raw →ₗ[ℂ] Label}


/-- Normalized representatives are required only on the independent positive columns. -/
def InitialValues (q : ℕ → Module.End ℂ Label) (R : Renormalization tr) : Prop :=
  ∀ n, ∀ V ∈ Label.dim (n+2), Z V = 0 → q n V = 0 →
    ∃ P, fam R V = plainFam P ∧ V.val = classicalZero.mkQ P

structure Lifted (q : ℕ → Module.End ℂ Label) (R : Renormalization tr) : Prop where
  compatible : Compatible R
  covariant : OneMap.Covariant R
  zero : ∀ V, fam R (Z V) = 0
  inputs : InitialValues q R

theorem Lifted.decode_initial (h : Lifted q R) (r : Represents b)
    (i N : ℕ) (hV : V ∈ Label.dim (n+2)) (e : Z V = 0) (u : q n V = 0) :
    collapse R b i N V = V := by
  obtain ⟨P,g,w⟩ := h.inputs n _ hV e u
  rw [collapse_apply,g,plainFam_apply,decode_single,r P V w]
  rfl

theorem Lifted.decode_part (h : Lifted q R) (sp : Aligned q) (r : Represents b)
    (i N : ℕ) (hV : V ∈ Label.dim (n+2)) (u : q n V = 0) :
    collapse R b i N V = V - Z V := by
  have t := sub_mem hV (Z_level hV)
  have z : Z (V - Z V) = 0 := by rw [map_sub,Z_idem,sub_self]
  have f : q n (V - Z V) = 0 := by rw [map_sub,sp.2,u,map_zero,sub_zero]
  have k := h.decode_initial r i N t z f
  have a : collapse R b i N (Z V) = 0 := by
    rw [collapse_apply,h.zero]
    exact map_zero _
  rwa [map_sub,a,sub_zero] at k

theorem Lifted.recover (h : Lifted q R) (sp : Aligned q) (r : Represents b)
    (i N : ℕ) (V : Label) : decode b (fam R V i N) = V - Z V := by
  have e := closed_zero sp.1 (decoded_errors h.compatible b i N) (by
    intro n W hW u
    rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
      h.decode_part sp r i N hW u,sub_self]) V
  exact sub_eq_zero.mp e

theorem Lifted.kernel (h : Lifted q R) (sp : Aligned q) (i N : ℕ) (V : Label) :
    fam R V i N = 0 ↔ V = Z V := by
  constructor
  · intro e
    obtain ⟨b,r⟩ := retraction
    have f := h.recover sp r i N V
    rw [e,map_zero] at f
    exact sub_eq_zero.mp f.symm
  intro e
  rw [e,h.zero]
  rfl

theorem Lifted.injective (h : Lifted q R) (sp : Aligned q) (i N : ℕ)
    (zV : Z V = 0) (zW : Z W = 0) (e : fam R V i N = fam R W i N) : V = W := by
  obtain ⟨b,r⟩ := retraction
  have a := congrArg (decode b) e
  rwa [h.recover sp r,h.recover sp r,zV,zW,sub_zero,sub_zero] at a

/-! One exact compatible assignment, with a left inverse at every cutoff on the positive-gluino part. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}
variable {b : Raw →ₗ[ℂ] Label}


theorem chosen_seeds (tr : Trajectory) (sp : Splits q) :
    ∃ J : ℕ → Renormalization tr, Seeds J ∧
      ∀ n, RawSeed tr n (q n) (fam (J (n+1))) := by
  choose J h b using fun n => seed_exists tr (sp n)
  exact ⟨fun k => J (k-1),fun k => h _,fun n => b n⟩

theorem construct (tr : Trajectory) (sp : Aligned q) : ∃ R : Renormalization tr, Lifted q R := by
  obtain ⟨J,h,b⟩ := chosen_seeds tr sp.1
  obtain ⟨R,c,s,z,x⟩ := arbitrary_gluinos sp h
  refine ⟨R,c,s,z,?_⟩
  intro n V hV e u
  rw [x n V hV e u]
  exact (b n).2 V hV u

theorem no_old (p : Module.End ℂ Label) (s : Split 4 p) (V : Label) : p V = 0 := by
  have h : p V ∈ cover 4 := s.onto V
  obtain ⟨W,hW,U,hU,e⟩ := in_cover.mp h
  have hw : W = 0 := by simpa [labelDim_five] using hW
  have hu : U = 0 := by
    funext μ
    have g := OneMap.dim_mono (by decide : 4 ≤ 5) (mem_vec.mp hU μ)
    exact (Submodule.mem_bot ℂ).mp (labelDim_five ▸ g)
  rw [← e,hw,hu,map_zero,add_zero]

theorem Z_singlet (α β : Fin 4) : Z (singlet α β) = 0 := by
  apply Subtype.ext
  rw [Z_rep (P := singletRaw α β) rfl]
  simp only [singletRaw, map_sum,bosons_word, species_cons,count_gluino]
  simp [species]

theorem Lifted.singlet_rep (h : Lifted q R) (sp : Aligned q) (α β : Fin 4) :
    ∃ P, fam R (singlet α β) = plainFam P ∧ (singlet α β).val = classicalZero.mkQ P :=
  h.inputs 4 _ (singlet_mem α β) (Z_singlet α β) (no_old _ (sp.1 4) _)

theorem Lifted.nonzero (h : Lifted q R) (sp : Aligned q) (i N : ℕ) :
    fam R (singlet 0 1) i N ≠ 0 := by
  intro z
  have e := (h.kernel sp i N _).mp z
  rw [Z_singlet] at e
  exact singlet_not_freeNull (e.symm ▸ (zero_mem freeNull))

#print axioms TotalJets.Represents
#print axioms TotalJets.retraction
#print axioms TotalJets.reverseD
#print axioms TotalJets.reverseD_cons
#print axioms TotalJets.reverseD_perm
#print axioms TotalJets.reverseD_put
#print axioms TotalJets.Coefficients
#print axioms TotalJets.decode
#print axioms TotalJets.decode_single
#print axioms TotalJets.decode_embed
#print axioms TotalJets.decode_S
#print axioms TotalJets.Intertwines
#print axioms TotalJets.closed_zero
#print axioms TotalJets.collapse
#print axioms TotalJets.collapse_apply
#print axioms TotalJets.Compatible.collapse
#print axioms TotalJets.decoded_errors
#print axioms TotalJets.InitialValues
#print axioms TotalJets.Lifted
#print axioms TotalJets.Lifted.decode_initial
#print axioms TotalJets.Lifted.decode_part
#print axioms TotalJets.Lifted.recover
#print axioms TotalJets.Lifted.kernel
#print axioms TotalJets.Lifted.injective
#print axioms TotalJets.chosen_seeds
#print axioms TotalJets.construct
#print axioms TotalJets.no_old
#print axioms TotalJets.Z_singlet
#print axioms TotalJets.Lifted.singlet_rep
#print axioms TotalJets.Lifted.nonzero

end TotalJets
end
