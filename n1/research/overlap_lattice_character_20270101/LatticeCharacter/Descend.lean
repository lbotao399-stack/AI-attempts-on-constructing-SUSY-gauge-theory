import LatticeCharacter.Internal
import LatticeDag.Split.Ring.Neutral

/-! The separated-word part of LatticeDag.RingSplit.exists_charge, factored out before its use of the rotation clause, variations or energy zero. Proof adapted from LatticeDag/Split/Ring/Neutral.lean. -/

noncomputable section

open Filter Topology Set Function
open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit LatticeDag
namespace LatticeCharacter

variable {P : Programme} {E : Euclid P}

/-- The separated word clause at mass zero, on the original selections. -/
def Invariant (X : Xi.Auxiliary P) (q : Module.End ℂ Label) : Prop :=
  ∀ (s : Selection P.R) (w : Word Label), SepA (tests w) →
    Tiny fun i N => corr0 X (s.p i) (s.c N) (w.map fun p => (q p.1,p.2)) -
      corr0 X (s.p i) (s.c N) w

theorem descended (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) {X : Xi.Auxiliary P} (zero : MassZero X)
    {q : Module.End ℂ Label} (order : ∀ V, q (q (q (q V))) = V)
    (wi : Invariant X q) (s : Selection P.R) :
    ∃ ch : Module.End ℂ (P.limit s).T.L, Surjective ch ∧ Preserves (P.limit s).T ch ∧
      ∀ V, (P.limit s).read (q V) = ch ((P.limit s).read V) := by
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  set ω := ChargeWitness.functional (kernelOf (E.G s) (P.limit s) B.onto)
  have R := rules cl r
  -- words of labels
  have lab (w : Word Label) (hw : SepA (tests w)) :
      ω (w.map fun p => ((P.limit s).read (q p.1), p.2)) = ω (w.map fun p => ((P.limit s).read p.1, p.2)) := by
    obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : Fin k → Label × Test), w = List.ofFn u := ⟨_, w.get, (List.ofFn_get w).symm⟩
    have su : Sp fun j => (u j).2 := (sepA_tests u).1 hw
    have h1 := hω (List.ofFn fun j => (q (u j).1, (u j).2)) ((sepA_tests _).2 su)
    have h2 := hω (List.ofFn u) hw
    have sq : SepA (tests ((List.ofFn u).map fun p => (q p.1, p.2))) := by simpa only [tests, List.map_map, Function.comp_def] using hw
    have t := (((wi s _ hw).add (zero s _ hw)).add (zero s _ sq).neg).congr (G := fun i N =>
      corrA P.R (s.p i) (s.c N) ((List.ofFn u).map fun p => (q p.1, p.2)) - corrA P.R (s.p i) (s.c N) (List.ofFn u)) (fun i N => by ring) |>.sub strictMono_id he
    have h2' : List.ofFn u = List.ofFn fun j => ((u j).1, (u j).2) := rfl
    rw [h2'] at h2 t ⊢
    simp only [corrA_ofFn, List.map_ofFn, Function.comp_def] at h1 h2 t ⊢
    exact eq_of_tiny h1 h2 t
  have qonto : Surjective q := fun V => ⟨q (q (q V)), order V⟩
  have sep := fun (V : (P.limit s).T.L) ne => separating cl r V ne
  have ker (V : Label) (hV : (P.limit s).read V = 0) : (P.limit s).read (q V) = 0 := by
    by_contra ne
    obtain ⟨g, w, sw, nz⟩ := sep _ ne
    choose j hj using fun x => B.onto x
    choose i hi using qonto
    have sw' : SepA (g :: tests w) := sw
    have t := lab ((V, g) :: w.map fun p => (i (j p.1), p.2)) (by
      show SepA (g :: tests _)
      simpa only [tests, List.map_map, Function.comp_def] using sw')
    simp only [List.map_cons, List.map_map, Function.comp_def, hi, hj, hV] at t
    have idm : (w.map fun p => (p.1, p.2)) = w := by simp
    rw [idm] at t
    exact nz (t.trans (w_zero R (by simpa only [tests, List.map_map, Function.comp_def] using sw')))
  obtain ⟨ch, hc⟩ := FieldNodes.descend B.onto q ker
  have inv (w : Word (P.limit s).T.L) (hw : SepA (tests w)) : ω (w.map fun p => (ch p.1, p.2)) = ω w := by
    choose j hj using fun x => B.onto x
    have t := lab (w.map fun p => (j p.1, p.2)) (by simpa only [tests, List.map_map, Function.comp_def] using hw)
    simp only [List.map_map, Function.comp_def, hc, hj] at t
    simpa using t
  have o4 (V) : ch (ch (ch (ch V))) = V := by
    obtain ⟨V, rfl⟩ := B.onto V
    rw [← hc, ← hc, ← hc, ← hc, order]
  have conto : Surjective ch := fun V => ⟨ch (ch (ch V)), o4 V⟩
  refine ⟨ch,conto,fun w hw => ?_,hc⟩
  unfold replace
  obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : Fin k → (P.limit s).T.L × Test), w = List.ofFn u := ⟨_, w.get, (List.ofFn_get w).symm⟩
  choose j hj using fun x => B.onto x
  have c1 := B.continues k fun i => j (ch (u i).1)
  have c2 := B.continues k fun i => j (u i).1
  simp only [hj] at c1 c2
  rw [List.map_ofFn]
  refine vev_eq c1 c2 (fun x hx => ?_) (fun i => (u i).2) fun i => hw _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
  have ix : Injective x := fun a b e => by
    by_contra n
    rcases lt_or_gt_of_ne n with l | l
    · exact (hx _ _ l).ne (by rw [e])
    · exact (hx _ _ l).ne (by rw [e])
  rw [B.value k _ x hx, B.value k _ x hx, ← kernel_read B ix, ← kernel_read B ix]
  simp only [hj]
  exact kernel_inv cl r inv (fun i => (u i).1) ix

end LatticeCharacter

#print axioms LatticeCharacter.descended
