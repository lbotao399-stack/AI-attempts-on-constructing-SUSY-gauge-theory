import FieldBasis.Tests

/-! # Uniqueness of insertions and of reconstructed values -/

noncomputable section
namespace FieldBasis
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
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}
open TensorJets

/-! Uniqueness in all separated insertions and in every built theory -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}

open LatticeDag.NameList LatticeDag.Construct
variable {names : FieldNodes.Names} {T : Fin 2 → Module.End ℂ Label}

variable {τ : Module.End ℂ Label} {E : Euclid P₀}
open LatticeDag.Split LatticeDag.BoundsSplit
variable {O : Selection P₀.R → Moves} {H : Selection P₀.R → Points}
variable {Y : Ordered.Fields P₀} {notes : BoundsSplit.Notes P₀.tr}
variable {aux : LatticeGap.Xi.Auxiliary P₀} {t : Selection P₀.R → Mixture}


/-- The discrepancy is invisible to every separated experiment. No estimated rates or
convergence of the unmarked words are required. -/
def invisible (A : Renormalization P₀.tr) (s : Selection P₀.R) (V : Label) : Prop :=
  ∀ (g : Test) (w : Word Label), SepA (g :: tests w) →
    Tiny fun i N => corrAO A (s.p i) (s.c N) ((V,g)::w)

theorem same_insertions (d : FluxIsVariation P₀ A C δ) (e : FluxIsVariation P₀ A C τ)
    (s : Selection P₀.R) (V : Label) : invisible A s (δ V - τ V) := by
  intro g w h
  obtain ⟨F,u⟩ := exists_plateau h
  obtain ⟨x,p⟩ := d s V g
  obtain ⟨y,r⟩ := e s V g
  have a : x = y :=
    empty_unique (reading_empty (W := δ V) (C := C) p u.nil)
      (reading_empty (W := τ V) (C := C) r u.nil)
  subst y
  refine ((r F w u).add (p F w u).neg).congr fun i N => ?_
  have k := slot_add A (s.p i) (s.c N) [] w g (δ V - τ V) (τ V)
  simp only [List.nil_append,sub_add_cancel] at k
  rw [k]
  ring

theorem invisible.read_zero (w : SeparatedWordsO P₀ A E)
    (B : Built s.S (E.G s) (E.o s) (P₀.limit s))
    (cl : Clauses (P₀.limit s).T (kernelOf (E.G s) (P₀.limit s) B.onto))
    (v : invisible A s V) : (P₀.limit s).read V = 0 := by
  have r := OneMap.rep_omegaOf (kernelOf (E.G s) (P₀.limit s) B.onto)
  by_contra ne
  obtain ⟨g,l,hs,nz⟩ := LatticeDag.Xi.separating cl r _ ne
  obtain ⟨l,rfl⟩ := lift_word (s := s) B.onto l
  have a : SepA (g :: tests l) := by
    have h : tests (((P₀.limit s).read V,g) :: rd s l) = g :: tests l := by
      change g :: tests (rd s l) = _
      rw [tests_rd]
    rwa [h] at hs
  have b := tiny_wordsO (R' := A) w s B (w := (V,g)::l) a
  exact nz (tiny_const (((v g l a).add b.neg).congr fun i N => by rw [rd_cons]; ring))

theorem same_read (w : SeparatedWordsO P₀ A E) (d : FluxIsVariation P₀ A C δ)
    (e : FluxIsVariation P₀ A C τ) (B : Built s.S (E.G s) (E.o s) (P₀.limit s))
    (cl : Clauses (P₀.limit s).T (kernelOf (E.G s) (P₀.limit s) B.onto))
    (V : Label) : (P₀.limit s).read (δ V) = (P₀.limit s).read (τ V) := by
  rw [← sub_eq_zero,← map_sub]
  exact (same_insertions d e s V).read_zero w B cl

/-! Transport between all smooth realizations, including the zero point sector -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}

open LatticeDag.NameList LatticeDag.Construct
variable {names : FieldNodes.Names} {T : Fin 2 → Module.End ℂ Label}

variable {τ : Module.End ℂ Label} {E : Euclid P₀}
open LatticeDag.Split LatticeDag.BoundsSplit
variable {O : Selection P₀.R → Moves} {H : Selection P₀.R → Points}
variable {Y : Ordered.Fields P₀} {notes : BoundsSplit.Notes P₀.tr}
variable {aux : LatticeGap.Xi.Auxiliary P₀} {t : Selection P₀.R → Mixture}

open MeasureTheory
variable {H₀ : Selection P₀.R → Points}


/-- The word estimates fix all the values that occur in reconstruction. -/
theorem same_points (a : LatticeOpen.Words P₀ O Y H₀) (b : LatticeOpen.Words P₀ O Y H)
    (s : Selection P₀.R) (k : ℕ) (x : Fin k → E4) (V : Fin k → Label)
    (hx : Injective x) : H₀ s k x V = H s k x V := by
  have p : ContinuousOn (fun x => H₀ s k x V) {x | Injective x} :=
    (a.smooth s k V).continuousOn
  have q : ContinuousOn (fun x => H s k x V) {x | Injective x} :=
    (b.smooth s k V).continuousOn
  rw [← sub_eq_zero]
  apply Split.zero_of_sep (p.sub q) _ hx
  intro f hf
  simp only [Pi.sub_apply,sub_mul]
  erw [integral_sub (density_int p hf) (density_int q hf)]
  exact sub_eq_zero.mpr (empty_unique (a.words s k V f hf) (b.words s k V f hf))

theorem same_kernel (a : LatticeOpen.Words P₀ O Y H₀) (b : LatticeOpen.Words P₀ O Y H)
    (s : Selection P₀.R) : FieldNodes.null (H₀ s) = FieldNodes.null (H s) := by
  ext V
  constructor
  · intro h k j W x hx
    rw [← same_points a b s k x _ hx,h k j W x hx]
  intro h k j W x hx
  rw [same_points a b s k x _ hx,h k j W x hx]

theorem transfer_built (a : LatticeOpen.Words P₀ O Y H₀) (b : LatticeOpen.Words P₀ O Y H)
    {M : Mixture} (B : Built s.S (H₀ s) (opsOf O s) M) :
    Built s.S (H s) (opsOf O s) M where
  euclidean := B.euclidean
  value := by
    intro k V x h
    have u : StrictMono (fun i => x i 0) := fun {i j} ij => h i j ij
    exact (B.value k V x h).trans (same_points a b s k x V
      (fun _ _ e => u.injective (congrArg (· 0) e)))
  continues := B.continues
  onto := B.onto
  dim := B.dim
  ker := B.ker.trans (same_kernel a b s)
  star := B.star
  rot := B.rot
  der := B.der
  spaces := B.spaces
  rotations := B.rotations
  fields := B.fields
  relativity := B.relativity
  locality := B.locality

theorem transfer_chosen (a : LatticeOpen.Words P₀ O Y H₀) (b : LatticeOpen.Words P₀ O Y H)
    (c : Chosen (withLimit P₀ t) ⟨opsOf O,H⟩) :
    Chosen (withLimit P₀ t) ⟨opsOf O,H₀⟩ := by
  intro s h
  obtain ⟨M,B⟩ := h
  exact transfer_built b a (c s ⟨M,transfer_built a b B⟩)

#print axioms FieldBasis.invisible
#print axioms FieldBasis.same_insertions
#print axioms FieldBasis.invisible.read_zero
#print axioms FieldBasis.same_read
#print axioms FieldBasis.same_points
#print axioms FieldBasis.same_kernel
#print axioms FieldBasis.transfer_built
#print axioms FieldBasis.transfer_chosen

end FieldBasis
end
