import SectorGap.Punctured
import GoT.Proof.AxialReal
import GoT.Proof.LabelAlgebra
import GoT.Proof.FieldTranslation
import GoT.Proof.DescentForm
import WardProof.StarDescent

/-!
# The missing transfers pass to the physical stress tensor

The common subspace keeps both a label and its parity image.
It is invariant under variations on the common domain. Inverting
the measured current identities then gives the energy density.
-/

noncomputable section
open scoped GoT.LineDeriv GoT.FourierTransform ComplexConjugate
open GoT GoT.Band GoT.PoincareRep Set

namespace SectorGap.Frequency

variable {T : Theory} {O : Set E4}

def quiet (T : Theory) (O : Set E4) : Submodule ℂ T.L where
  carrier := {V | Silent (T := T) V O}
  zero_mem' := fun f _ _ => by simp
  add_mem' := by
    intro x y hx hy f k a
    rw [map_add,LinearMap.add_apply,hx f k a,hy f k a,add_zero]
  smul_mem' := by
    intro c x hx f k a
    rw [map_smul,LinearMap.smul_apply,hx f k a,smul_zero]

def stable (T : Theory) (O : Set E4) : Submodule ℂ T.L :=
  quiet T O ⊓ (quiet T O).comap T.par

theorem variations (h : SYM T) {V : T.L} (e : V ∈ stable T O) (a : Fin 2) :
    T.δ a V ∈ stable T O ∧ T.δb a V ∈ stable T O := by
  have both (W : T.L) (k : W ∈ stable T O) : T.δ a W ∈ quiet T O ∧ T.δb a W ∈ quiet T O := by
    have w : Silent (T := T) W O := k.1
    have p : Silent (T := T) (T.par W) O := k.2
    constructor
    · intro f cf sf
      rw [← (h.variation a W f).1,w f cf sf,p f cf sf,mul_zero,zero_mul,sub_zero]
    · intro f cf sf
      rw [← (h.variation a W f).2,w f cf sf,p f cf sf,mul_zero,zero_mul,sub_zero]
  obtain ⟨par,hp,_⟩ := Proof.LabelAlgebra Proof.FieldTranslation T h
  have k : T.par V ∈ stable T O := ⟨e.2,show T.par (T.par V) ∈ quiet T O by rw [par]; exact e.1⟩
  refine ⟨⟨(both V e).1,?_⟩,⟨(both V e).2,?_⟩⟩
  · change T.par (T.δ a V) ∈ quiet T O
    rw [(hp a V).1]
    exact (quiet T O).neg_mem (both _ k).1
  · change T.par (T.δb a V) ∈ quiet T O
    rw [(hp a V).2]
    exact (quiet T O).neg_mem (both _ k).2

theorem derivatives (h : SYM T) {V : T.L} (e : V ∈ stable T O) (j : Fin 4) :
    T.der j V ∈ stable T O := by
  have d (W : T.L) (s : Silent (T := T) W O) : Silent (T := T) (T.der j W) O := by
    intro f k a
    let g := ∂_{EuclideanSpace.single j (1 : ℝ)} f
    have sub : tsupport (symbol (-g)) ⊆ tsupport (symbol f) :=
      ts_mono fun p hp => by dsimp only [g]; rw [symbol_deriv,hp,mul_zero]
    have z := s (-g) ((show IsCompact (tsupport (symbol f)) from k).of_isClosed_subset
      (isClosed_tsupport _) sub) (sub.trans a)
    rw [map_neg,neg_eq_zero] at z
    rw [h.field_der W j f g (fun _ => rfl),z,smul_zero]
  refine ⟨d V e.1,?_⟩
  change T.par (T.der j V) ∈ quiet T O
  rw [(Proof.LabelAlgebra Proof.FieldTranslation T h).2.2.1 j V]
  exact d _ e.2

theorem from_spin (S : Submodule ℂ T.L) (v : Fin 4 → T.L)
    (e : ∀ i j, T.bi v i j ∈ S) (μ) : v μ ∈ S := by
  rw [WardProof.StarDescent.of_bi (T := T) v μ]
  exact S.smul_mem _ (S.sum_mem fun a _ => S.sum_mem fun b _ => S.smul_mem _ (e a b))

theorem stress (h : SYM T) (r : ∀ i j, T.bi T.R i j ∈ stable T O)
    (b : T.φb ∈ stable T O) (μ ν : Fin 4) : T.Θ μ ν ∈ stable T O := by
  let S := stable T O
  have R := from_spin (T := T) S T.R r
  have J (a : Fin 2) (j : Fin 4) : T.J j a ∈ S := by
    apply from_spin (T := T) S (fun k => T.J k a) _ j
    intro i l
    have e := (variations h (r i l) a).1
    rw [h.δR] at e
    exact sub_add_cancel (T.bi (fun k => T.J k a) i l)
      ((4 * T.r / 3 * eps a i) • T.lamb l) ▸
        S.add_mem e (S.smul_mem _ (variations h b l).2)
  let W (k : Fin 4) := T.Θ μ k + (1/2:ℂ) • T.C1 μ k + (1/4:ℂ) • T.C3 μ k
  have w : W ν ∈ S := by
    refine from_spin (T := T) S W ?_ ν
    intro i j
    have e := (variations h (J i μ) j).2
    rw [h.δbJ] at e
    have nz : (T.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.a_pos.ne'
    have z : (T.a : ℂ) • T.bi W i j ∈ S := e
    simpa only [inv_smul_smul₀ nz] using S.smul_mem (T.a : ℂ)⁻¹ z
  have div : T.divR ∈ S := S.sum_mem fun i _ => derivatives h (R i) i
  have c : T.C1 μ ν ∈ S := by
    unfold Theory.C1
    refine S.sub_mem (derivatives h (R μ) ν) ?_
    split
    · exact div
    · exact S.zero_mem
  have d : T.C3 μ ν ∈ S :=
    S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (derivatives h (R j) i)
  have t := S.sub_mem (S.sub_mem w (S.smul_mem (1/4:ℂ) d)) (S.smul_mem (1/2:ℂ) c)
  simpa only [W,add_sub_cancel_right] using t

theorem energy_silent (h : SYM T) {m : ℝ} (gap : T.U.SpectrumIn (gapped m))
    (all : ∀ V ∈ T.dim 6, T.par V = V → CCR T V) :
    Silent (T := T) (T.momentumDensity 0) (punctured m) := by
  have mem (V : T.L) (d : V ∈ T.dim 6) (p : T.par V = V) : V ∈ stable T (punctured m) := by
    have z : V ∈ quiet T (punctured m) := puncture h gap (all V d p)
    exact ⟨z,show T.par V ∈ quiet T (punctured m) by rwa [p]⟩
  have st := stress h (fun i j => mem _ (DescentForm.dim_bi h i j) (AxialReal.par_R h i j))
    (mem _ h.φ_dim.2 (h.φ_scalar _).2) 0 0
  change T.momentumDensity 0 ∈ quiet T (punctured m)
  exact (quiet T _).smul_mem _ st.1

end SectorGap.Frequency

#print axioms SectorGap.Frequency.variations
#print axioms SectorGap.Frequency.derivatives
#print axioms SectorGap.Frequency.stress
#print axioms SectorGap.Frequency.energy_silent
