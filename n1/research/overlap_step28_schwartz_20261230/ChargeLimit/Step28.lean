import ChargeLimit.PhysicalSpace

/-! Step 28 on the *algebraic* Schwartz-word domain in a Wightman sector.
The hypotheses do not supply an operator, charge limits or action on null
vectors. The remaining infrared hypothesis is a finite-radius bound. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {z y : ℂ}

theorem domain_dense (W : SectorBase T) : Dense (T.domain : Set T.H) := by
  refine W.cyclic.mono ?_
  exact Submodule.span_le.mpr fun u hu => by
    obtain ⟨w,rfl⟩ := hu
    exact Subtype.property _

/-- Choose D to consist of finite linear combinations of the vacuum
words of the target fields. Cyclicity by itself would only imply density. -/
def WordCore (W : SectorBase T) : Prop := ∀ u, u ∈ polynomials (kinBase W)

abbrev WordDomain (W : IsWightman T) := WordCore (base W)

def presentation (W : SectorBase T) (D : WordCore W) (G : Energy T) :
    Words T.domain Word where
  Ω := vacuum (kinBase W)
  E := G.E
  T := shifts (kinBase W)
  A := product T
  starA := reverseProduct T
  P w n := product T (truncate n w)
  starP w n := reverseProduct T (truncate n w)
  sign w := Physical.sign (grade w)
  unit := ⟨[],rfl,rfl⟩
  dense := domain_dense W
  span := D
  adjoint := product_adj (kinBase W)
  acts w := (word_acts (kinBase W) G w).1
  actsStar w := (word_acts (kinBase W) G w).2

theorem local_pair (K : Current T) (W : Kinematics T) (h : Profile)
    (i j : Word) (n : ℕ) :
    (shifts W).Separated (12 * radius n)
      (reverseProduct T (truncate n i) (product T (truncate n j) (vacuum W)))
      (reverseProduct T (truncate n j) (product T (truncate n i) (vacuum W))) ∨
    ⟪(reverseProduct T (truncate n i) (product T (truncate n j) (vacuum W)):T.H),
      (K.J h n (vacuum W):T.H)⟫_ℂ = 0 := by
  have ha := (local_products T n i).2.mul (local_products T n j).1
  have hb := (local_products T n j).2.mul (local_products T n i).1
  have he := (product_adj W (truncate n i)).symm.mul (product_adj W (truncate n j))
  rw [Bool.xor_comm] at hb
  cases hp : xor (grade i) (grade j) with
  | false =>
    rw [hp] at ha
    exact Or.inr (even_odd (ha.graded W) ((K.odd 3).graded W (h n)))
  | true =>
    rw [hp] at ha hb
    rw [show 12 * radius n = 6 * (2 * radius n) by ring]
    exact Or.inl (odd_separated W (by have := radius_pos n; positivity) ha hb he)

def Infrared (W : Kinematics T) (K : Current T) : Prop :=
  ∀ h : Profile, VacuumBound (shifts W) fun n => (K.J h n (vacuum W):T.H)

theorem finite (W : SectorBase T) (D : WordCore W) (G : Energy T) (K : Current T)
    (v : Infrared (kinBase W) K) : FiniteCurrent (presentation W D G) K.J where
  acts h := (K.odd 3).acts G h.rescaled.grows
  actsNext h := (K.odd 3).acts G h.rescaled.grows.next
  stable w := K.stable (kinBase W) w
  modulus := v
  localPair h i j := ⟨12,by norm_num,local_pair K (kinBase W) h i j⟩

abbrev Charge (T : QuantumTheory) := Fin 2 → T.domain →ₗ[ℂ] T.H

def Strong (W : Kinematics T) (K : Current T) (q : T.domain →ₗ[ℂ] T.H) : Prop :=
  ∀ (w : Word) (h : Profile), Tendsto
    (fun n => (bracket (K.J h n) (product T w) (sign (grade w)) (vacuum W) : T.H))
    atTop (𝓝 (q (product T w (vacuum W))))

/-- Characterization by *one* weak limit or by strong graded
commutators. Representation is required for every allowed profile. -/
structure LimitPair (W : Kinematics T) (c : conserved T z y) (Q Qstar : Charge T) : Prop where
  weak : ∀ α, Represents (direct c α).J (Q α)
  weakStar : ∀ α, Represents (opposite W c α).J (Qstar α)
  strong : ∀ α, Strong W (direct c α) (Q α)
  strongStar : ∀ α, Strong W (opposite W c α) (Qstar α)
  adjoint : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ
  vacuum : ∀ α (Ω : T.domain), (Ω:T.H) = T.vacuum → Q α Ω = 0 ∧ Qstar α Ω = 0

/-- Matches the literal quantifiers in Paper.Supersymmetry.charge. -/
theorem LimitPair.charge {W : Kinematics T} {c : conserved T z y} {Q S : Charge T}
    (a : LimitPair W c Q S) (α : Fin 2) (h : ℕ → Test) (hh : IsChargeSequence h)
    (ψ χ : T.domain) : Tendsto
      (fun R => ⟪(ψ:T.H),T.supercurrent z y 3 (Fin.castAdd 2 α) (h R) χ⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ) :=
  a.weak α χ ⟨h,hh⟩ ψ

theorem LimitPair.closed {W : SectorBase T} {c : conserved T z y} {Q S : Charge T}
    (a : LimitPair (kinBase W) c Q S) (α : Fin 2) :
    operator (Q α) ≤ (operator (S α)).adjoint ∧ operator (S α) ≤ (operator (Q α)).adjoint ∧
    (operator (Q α)).IsClosable ∧ (operator (S α)).IsClosable ∧
    (operator (Q α)).closure.IsClosed ∧ (operator (S α)).closure.IsClosed :=
  closable (domain_dense W) (a.adjoint α)

theorem LimitPair.unique {W : SectorBase T} {c : conserved T z y} {Q S Q' S' : Charge T}
    (a : LimitPair (kinBase W) c Q S) (b : LimitPair (kinBase W) c Q' S') :
    Q = Q' ∧ S = S' :=
  ⟨funext fun α => Represents.unique (domain_dense W) (a.weak α) (b.weak α),
    funext fun α => Represents.unique (domain_dense W) (a.weakStar α) (b.weakStar α)⟩

/-- This uniqueness uses only the action on vacuum words. -/
theorem Strong.unique {W : SectorBase T} (D : WordCore W) {K : Current T}
    {Q S : T.domain →ₗ[ℂ] T.H} (h : Strong (kinBase W) K Q) (k : Strong (kinBase W) K S) : Q = S := by
  apply LinearMap.ext
  intro u
  induction D u using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact tendsto_nhds_unique (h i standard) (k i standard)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul z x _ hx => rw [map_smul,map_smul,hx]

theorem step28 (W : SectorBase T) (D : WordCore W) (G : Energy T)
    (c : conserved T z y)
    (v : ∀ α, Infrared (kinBase W) (direct c α))
    (vstar : ∀ α, Infrared (kinBase W) (opposite (kinBase W) c α)) :
    ∃! pair : Charge T × Charge T, LimitPair (kinBase W) c pair.1 pair.2 := by
  have hd (α : Fin 2) := (finite W D G _ (v α)).construct.exists
  have hs (α : Fin 2) := (finite W D G _ (vstar α)).construct.exists
  choose Q hQ using hd
  choose S hS using hs
  have ha : LimitPair (kinBase W) c Q S := {
    weak := fun α => (hQ α).1
    weakStar := fun α => (hS α).1
    strong := fun α => (hQ α).2.1
    strongStar := fun α => (hS α).2.1
    adjoint := fun α => Represents.adjoint (hQ α).1 (hS α).1
      fun h n => current_adj (kinBase W) z y 3 (Fin.castAdd 2 α) (h n)
    vacuum := fun α Ω he => by
      have hv : Ω = vacuum (kinBase W) := Subtype.ext he
      rw [hv]
      exact ⟨(hQ α).2.2,(hS α).2.2⟩ }
  exact ⟨(Q,S),ha,fun pair b => Prod.ext (b.unique (W:=W) ha).1 (b.unique (W:=W) ha).2⟩

theorem step19_agreement {W : SectorBase T} (D : WordCore W) {G : Energy T}
    {c : conserved T z y} {Q S : Charge T} (a : LimitPair (kinBase W) c Q S)
    {Q₀ S₀ : Charge T}
    (hq : ∀ α, CompactAction (kinBase W) G (direct c α) (Q₀ α))
    (hs : ∀ α, CompactAction (kinBase W) G (opposite (kinBase W) c α) (S₀ α)) :
    Q = Q₀ ∧ S = S₀ :=
  ⟨funext fun α => Strong.unique D (a.strong α) (hq α).on_schwartz,
    funext fun α => Strong.unique D (a.strongStar α) (hs α).on_schwartz⟩

end ChargeLimit.Physical
