import LatticeDag.Split.Fields.Refl5
import LatticeDag.Split.Fields.Words
import WardProof.UnitaryDense

/-!
# The clauses of `Rotations` about labels

`null_rot` follows from the covariance of the functions under the unitary rotations, because `rot` is polynomial in the group element and the unitary pairs are Zariski dense.
`star_rot` follows from its case `(A, 1)` with `A` unitary: the reflection exchanges the two factors of `Spin(4)`, so the case `(1, B)` is the reflected one.
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes MeasureTheory Matrix LatticeDag.Symmetry
open scoped ComplexConjugate

/-- The clause `covariant` of `RotationClauses`. -/
def Turns (G : Points) (o : Ops) : Prop := ∀ k (A B : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ →
  ∀ x x' : Fin k → E4, Injective x → (∀ j, euc (x' j) = A.1 * euc (x j) * B.1ᵀ) → ∀ V, G k x' (fun j => o.rot (A, B) (V j)) = G k x V

section
variable {G : Points} {o : Ops}

theorem rot_inv (g : SL2 × SL2) (V : Label) : o.rot g (o.rot g⁻¹ V) = V := by
  have : o.rot g * o.rot g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact congrArg (fun T : Module.End ℂ Label => T V) this

theorem null_rot_unitary (co : Turns G o) {A B : SL2} (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) {V : Label} (hV : V ∈ null G) :
    o.rot (A, B) V ∈ null G := by
  intro k i V' x hx
  obtain ⟨R, hR⟩ := exists_rotation A B hA hB
  have e : update V' i (o.rot (A, B) V) = fun j => o.rot (A, B) (update (fun j => o.rot (A, B)⁻¹ (V' j)) i V j) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp only [update_of_ne h]; exact (rot_inv _ _).symm
  rw [e, co k A B hA hB (fun j => R.symm (x j)) x (R.symm.injective.comp hx) (fun j => by rw [← hR, R.apply_symm_apply])]
  exact hV k i _ _ (R.symm.injective.comp hx)

/-- **`null_rot` from the covariance.** -/
theorem null_rot_of_turns (co : Turns G o) (g : SL2 × SL2) (V : Label) (hV : V ∈ null G) : o.rot g V ∈ null G := by
  obtain ⟨A, B⟩ := g
  intro k i V' x hx
  obtain ⟨p, hp⟩ := o.rot_poly V ((G k x).toLinearMap V' i)
  have key := WardProof.UnitaryDense p (fun A B hA hB => (hp A B).symm.trans (null_rot_unitary co hA hB hV k i V' x hx)) A B
  exact (hp A B).trans key

/-! ## The adjoint -/

/-- The complex conjugate matrix. -/
def cj : SL2 →* SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ)

theorem cj_val (A : SL2) : (cj A).1 = A.1.map conj := rfl

theorem cj_cj (A : SL2) : cj (cj A) = A := by
  ext i j; simp [cj]

theorem cj_unitary {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) : (cj A).1 ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff] at h ⊢
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.map conj) h
  simp only [Matrix.map_mul] at this
  rw [cj_val]
  convert this using 1
  ext i j; simp [Matrix.one_apply, apply_ite]

/-- `star` turns `rot g` into `rot` of the reflected rotation. -/
def StarAt (G : Points) (o : Ops) (g : SL2 × SL2) : Prop := ∀ V, o.star (o.rot g V) - o.rot (cj g.2, cj g.1) (o.star V) ∈ null G

theorem StarAt.mul (nr : ∀ g, ∀ V ∈ null G, o.rot g V ∈ null G) {g h : SL2 × SL2} (a : StarAt G o g) (b : StarAt G o h) : StarAt G o (g * h) := by
  intro V
  have e1 : o.rot (g * h) V = o.rot g (o.rot h V) := by rw [map_mul]; rfl
  have e2 : o.rot (cj (g * h).2, cj (g * h).1) (o.star V) = o.rot (cj g.2, cj g.1) (o.rot (cj h.2, cj h.1) (o.star V)) := by
    rw [Prod.snd_mul, Prod.fst_mul, map_mul, map_mul, ← Prod.mk_mul_mk, map_mul]; rfl
  rw [e1, e2]
  have := add_mem (a (o.rot h V)) (nr (cj g.2, cj g.1) _ (b V))
  rw [map_sub] at this
  convert this using 1; abel

/-- The reflection exchanges the two factors. -/
theorem StarAt.swap (nr : ∀ g, ∀ V ∈ null G, o.rot g V ∈ null G) (ns : ∀ V ∈ null G, o.star V ∈ null G) (ss : ∀ V, o.star (o.star V) - V ∈ null G)
    {g : SL2 × SL2} (a : StarAt G o g) : StarAt G o (cj g.2, cj g.1) := by
  intro V
  show o.star (o.rot (cj g.2, cj g.1) V) - o.rot (cj (cj g.1), cj (cj g.2)) (o.star V) ∈ null G
  rw [cj_cj, cj_cj]
  have h1 := ns _ (a (o.star V))
  have h2 := ss (o.rot g (o.star V))
  have h3 := ns _ (nr (cj g.2, cj g.1) _ (ss V))
  rw [map_sub] at h1
  rw [map_sub, map_sub] at h3
  have := sub_mem h2 (add_mem h1 h3)
  convert this using 1; abel

/-- From the unitary rotations to all pairs, by polynomials. -/
theorem star_all (u : ∀ A B : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ → StarAt G o (A, B)) (A B : SL2) : StarAt G o (A, B) := by
  intro V k i V' x hx
  let l : Label →ₗ[ℂ] ℂ := (G k x).toLinearMap V' i
  let m : Label →ₗ[ℂ] ℂ :=
    { toFun := fun W => conj (l (o.star W))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by simp only [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, map_mul, Complex.conj_conj, RingHom.id_apply] }
  obtain ⟨p, hp⟩ := o.rot_poly V m
  obtain ⟨q, hq⟩ := o.rot_poly (o.star V) l
  let r : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ := MvPolynomial.rename (fun j => (!j.1, j.2)) (MvPolynomial.map (starRingEnd ℂ) q)
  have hr : ∀ A B : SL2, conj (l (o.rot (cj B, cj A) (o.star V))) = r.eval (entries A B) := fun A B => by
    rw [hq, MvPolynomial.eval_rename, MvPolynomial.eval_map, ← MvPolynomial.eval₂_id, MvPolynomial.eval₂_comp_left (starRingEnd ℂ)]
    congr 1
    funext ⟨b, a, c⟩
    cases b <;> simp [entries, cj_val]
  have e : ∀ A B : SL2, conj (l (o.star (o.rot (A, B) V) - o.rot (cj B, cj A) (o.star V))) = (p - r).eval (entries A B) := fun A B => by
    rw [map_sub, map_sub, hr, map_sub]
    exact congrArg (· - _) (hp A B)
  have z := WardProof.UnitaryDense (p - r) (fun A B hA hB => by rw [← e, show l _ = 0 from u A B hA hB V k i V' x hx, map_zero]) A B
  rw [← e] at z
  exact (map_eq_zero _).1 z

/-- **`star_rot` from the rotations `(A, 1)`, `A` unitary.** -/
theorem star_rot_of_left (nr : ∀ g, ∀ V ∈ null G, o.rot g V ∈ null G) (ns : ∀ V ∈ null G, o.star V ∈ null G) (ss : ∀ V, o.star (o.star V) - V ∈ null G)
    (left : ∀ A A' : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → A'.1 = A.1.map conj → ∀ V, o.star (o.rot (A, 1) V) - o.rot (1, A') (o.star V) ∈ null G)
    (A B A' B' : SL2) (hA : A'.1 = B.1.map conj) (hB : B'.1 = A.1.map conj) (V : Label) : o.star (o.rot (A, B) V) - o.rot (A', B') (o.star V) ∈ null G := by
  have l : ∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → StarAt G o (A, 1) := fun A h V => by
    show _ - o.rot (cj 1, cj A) _ ∈ _
    rw [map_one]; exact left A (cj A) h rfl V
  have u : ∀ A B : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ → StarAt G o (A, B) := fun A B a b => by
    have s := (l (cj B) (cj_unitary b)).swap nr ns ss
    simp only [map_one, cj_cj] at s
    have := (l A a).mul nr s
    rwa [Prod.mk_mul_mk, mul_one, one_mul] at this
  obtain rfl : A' = cj B := Subtype.ext hA
  obtain rfl : B' = cj A := Subtype.ext hB
  exact star_all u A B V

end

/-! ## The adjoint of a null label, without `star_rot` -/

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

section
variable (hA : Leaves R z D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o)
  (adj : ∀ V, D.θ 0 V - o.star V ∈ null G)
include hA adj

include hT pt in
/-- As `c_null_star`. Of the rotations only the parity on the null labels and their adjoints is used. -/
theorem null_star_of_par (par : ∀ V ∈ null G ⊔ Submodule.map o.star (null G), o.par V ∈ null G ⊔ Submodule.map o.star (null G)) :
    ∀ V ∈ null G, o.star V ∈ null G := by
  -- one starred null label at ordered times
  have z1 : ∀ k (i : Fin k) (V : Fin k → Label) (x : Fin k → E4), (∃ W ∈ null G, V i = o.star W) → (∀ a b, a < b → x a 0 < x b 0) → G k x V = 0 := by
    rintro k i V x ⟨W, hW, e⟩ hx
    refine zero_of_ordered (g := fun x => G k x V) (pt.smooth k V).continuousOn (fun f hf => ?_) hx
    rw [← pt.kernel k V f hf]
    choose Y hY using fun j => star_onto hA.conventions adj (G := G) (V j)
    let U : Fin k → Label := fun j => if j = i then W else Y j
    have hU : ∀ j, V j - o.star (U j) ∈ null G := fun j => by
      by_cases h : j = i
      · subst h; simp [U, e]
      · simp only [U, if_neg h]; exact hY j
    rw [S_mod pt hf hU]
    -- the reflected word
    let l : Wd := List.ofFn fun j : Fin k => (U j.rev, theta (f j.rev))
    have hl : Ordered l := tuple_ordered (ordered_theta hf)
    have hr : Reflected o l (List.ofFn fun j => (o.star (U j), f j)) := by
      unfold Reflected
      rw [List.forall₂_iff_get]
      refine ⟨by simp [l], fun j h1 h2 => ?_⟩
      simp only [l, List.length_ofFn] at h1
      have h3 : k - 1 - j < k := by omega
      have e : Fin.rev ⟨j, h1⟩ = ⟨k - 1 - j, h3⟩ := by ext; simp [Fin.val_rev]; omega
      simp only [l, List.get_eq_getElem, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, e]
      exact ⟨trivial, fun x => by rw [theta_apply, Complex.conj_conj]⟩
    have := c_real hA hT s pt adj _ _ hl hr
    rw [val_ofFn, val_ofFn] at this
    rw [this, S_congr pt (V' := update (fun j => U j.rev) i.rev 0) (ordered_theta hf) fun x hx => ?_, pt.kernel _ _ _ (ordered_theta hf)]
    · simp [(G k _).map_update_zero]
    · rw [(G k x).map_update_zero]
      have : (fun j : Fin k => U j.rev) = update (fun j => U j.rev) i.rev W := by
        funext j; by_cases h : j = i.rev
        · subst h; simp [U]
        · simp [h]
      rw [this]; exact hW k _ _ x hx
  -- all points
  have : (null G ⊔ (Submodule.map o.star (null G))) ≤ null G := by
    refine null_of_ordered pt _ (fun V hV => ?_) fun k i V x hV hx => ?_
    · exact par _ hV
    · have inj : Injective x := fun a b e => by
        rcases lt_trichotomy a b with l | l | l
        · have := hx a b l; rw [e] at this; exact (lt_irrefl _ this).elim
        · exact l
        · have := hx b a l; rw [e] at this; exact (lt_irrefl _ this).elim
      obtain ⟨a, ha, b, ⟨W, hW, rfl⟩, e⟩ := Submodule.mem_sup.1 hV
      have e2 : V = update V i (a + o.star W) := by rw [e, update_eq_self]
      rw [e2, (G k x).map_update_add, ha k i V x inj, zero_add]
      exact z1 k i _ x ⟨W, hW, by simp⟩ hx
  exact fun V hV => this (Submodule.mem_sup_right ⟨V, hV, rfl⟩)

/-- As `c_star_star`. -/
theorem star_star_of_null (ns : ∀ V ∈ null G, o.star V ∈ null G) (V : Label) : o.star (o.star V) - V ∈ null G := by
  let M : Submodule ℂ Label := Submodule.comap ((o.star.comp o.star : Label →ₗ[ℂ] Label) - LinearMap.id) (null G)
  have : (⊤ : Submodule ℂ Label) ≤ M := by
    rw [← hA.conventions.span, Submodule.span_le]
    intro v hv
    show o.star (o.star v) - v ∈ null G
    have h1 := ns _ (adj v)
    have h2 := adj (D.θ 0 v)
    rw [hA.conventions.theta_theta 0 v hv] at h2
    rw [map_sub] at h1
    have := neg_mem (add_mem h1 h2)
    convert this using 1; abel
  exact this (Submodule.mem_top : V ∈ ⊤)

end

/-- The parity keeps the null labels and their adjoints: the reflection of the lattice commutes with the parity of the lattice. -/
theorem par_null {G : Points} {o : Ops} (nr : ∀ g, ∀ V ∈ null G, o.rot g V ∈ null G) (adj : ∀ V, D.θ 0 V - o.star V ∈ null G)
    (hp : ∀ V, lpar V - o.par V ∈ null G) (hθ : ∀ V, D.θ 0 (lpar V) = lpar (D.θ 0 V)) :
    ∀ V ∈ null G ⊔ Submodule.map o.star (null G), o.par V ∈ null G ⊔ Submodule.map o.star (null G) := by
  have ln : ∀ V ∈ null G, lpar V ∈ null G := fun V hV => by
    have := add_mem (hp V) (nr (-1, -1) V hV); rwa [Ops.par, sub_add_cancel] at this
  intro V hV
  obtain ⟨a, ha, b, ⟨W, hW, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hV
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (nr _ a ha)) ?_
  have h1 := hp (o.star W)
  have h2 := ln _ (adj W)
  have h3 := adj (lpar W)
  rw [map_sub, ← hθ] at h2
  have e : o.par (o.star W) = (-(lpar (o.star W) - o.par (o.star W)) - (D.θ 0 (lpar W) - lpar (o.star W)) + (D.θ 0 (lpar W) - o.star (lpar W))) + o.star (lpar W) := by abel
  rw [e]
  exact add_mem (Submodule.mem_sup_left (add_mem (sub_mem (neg_mem h1) h2) h3)) (Submodule.mem_sup_right ⟨_, ln W hW, rfl⟩)

end LatticeDag.Split

#print axioms LatticeDag.Split.null_rot_of_turns
#print axioms LatticeDag.Split.star_rot_of_left
#print axioms LatticeDag.Split.null_star_of_par
#print axioms LatticeDag.Split.star_star_of_null
#print axioms LatticeDag.Split.par_null
