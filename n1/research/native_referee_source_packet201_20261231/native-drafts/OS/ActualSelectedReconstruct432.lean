import ActualSlabPatchAssembly432
import TargetReconstruction.Reconstruction

/-! Assemble actual selected carrier into the literal #2197
Euclidean input. Reflection positivity, large-time bound and
energy form are derived from the actual selected word read; they
are not repeated as kinematic assumptions. -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Matrix Complex MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Actual kinematics paid by the same selected marked point
functional and Step17 local-shell rotation source. The three
Hilbert/heat clauses are deliberately absent. -/
structure ActualSelectedKinematics (o : Ops V) (G : Points V) : Prop where
  empty : ∀ y v, G 0 y v=1
  smooth : ∀ k v, ContDiffOn ℝ ∞ (fun y=>G k y v) {y | Function.Injective y}
  even : ∀ k (i j : Fin k),i.val+1=j.val → ∀ v y,Function.Injective y →
    o.par (v i)=v i →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j)=G k y v
  odd : ∀ k (i j : Fin k),i.val+1=j.val → ∀ v y,Function.Injective y →
    o.par (v i)= -v i → o.par (v j)= -v j →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j)= -G k y v
  translation : ∀ k (a : Space) y v,Function.Injective y →
    G k (fun j=>y j+a) v=G k y v
  rotation : ∀ k (A B : SL2),A.val∈unitaryGroup (Fin 2) ℂ →
    B.val∈unitaryGroup (Fin 2) ℂ →
    ∀ y y' : Fin k→Space,Function.Injective y →
      (∀ j,quaternion (y' j)=A.val*quaternion (y j)*B.valᵀ) →
      ∀ v,G k y' (fun j=>o.rot (A,B) (v j))=G k y v
  real : ∀ w w',Decreasing w→Reflected o w w'→value G w'=conj (value G w)
  null_star : ∀ v,IsNull G v→IsNull G (o.star v)
  null_rot : ∀ g v,IsNull G v→IsNull G (o.rot g v)
  star_star : ∀ v,IsNull G (o.star (o.star v)-v)
  star_rot : ∀ A B A' B' : SL2,IsConj B A'→IsConj A B'→∀ v,
    IsNull G (o.star (o.rot (A,B) v)-o.rot (A',B') (o.star v))

/-- Named energy carrier source: actual finite patch family,
bounded by original alternating slab moments. Rows are literal
Earlier/Reflected pairings of the same selected G. -/
def ActualSelectedEnergySource (o : Ops V) (G : Points V)
    (vec : Word V→H) : Prop :=
  ∀ v : V,∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ×ℕ)),
    0≤C ∧ ∀ ε,0<ε→ε≤1→∀ f : Test,HasCompactSupport f →
    (∀ x∈tsupport f,|x 3|≤ε/2) →
    ∃ A : H→ₗ[ℂ] H,
      (∀ ψ,‖A ψ‖≤(C/ε^N*s.sup (schwartzSeminormFamily ℂ Space ℂ) f)*‖ψ‖) ∧
      ∀ w w' e u u' e' : Word V,
        Past w → Reflected o w w' →
        (∃ l,Earlier ε w l ∧ Reflected o l e) →
        Past u → Reflected o u u' → Earlier ε u e' →
        value G (e++(v,f)::e')=⟪vec w,A (vec u)⟫_ℂ

/-- Exact old reflection conjugacy for Past words is already
forced by the actual selected Gram and vacuum vector. The
all-Decreasing version uses the actual common translation of
compact words into Past, with the reflected opposite translation. -/
theorem actualPastReality {o : Ops V} {G : Points V}
    (vec : Word V→H) (h : ActualSelectedGram o G vec)
    (w w' : Word V) (hw : Past w) (hr : Reflected o w w') :
    value G w'=conj (value G w) := by
  have he : Past ([] : Word V) := by simp [Past,Decreasing]
  have hre : Reflected o ([] : Word V) [] := by simp [Reflected]
  have h1 := h.pair w [] w' hw he hr
  have h2 := h.pair [] w [] he hw hre
  simp only [List.append_nil] at h1
  simp only [List.nil_append] at h2
  rw [←h1,←h2]
  exact (inner_conj_symm (vec w) (vec [])).symm

/-- Euclidean source assembled with the actual selected reflection
carrier and derived finite matrix-element energy norm. -/
theorem actualSelectedEuclidean (o : Ops V) (G : Points V)
    (vec : Word V→H) (kin : ActualSelectedKinematics o G)
    (gram : ActualSelectedGram o G vec)
    (energy : ActualSelectedEnergySource o G vec) : Euclidean o G where
  empty := kin.empty
  smooth := kin.smooth
  even := kin.even
  odd := kin.odd
  translation := kin.translation
  rotation := kin.rotation
  positive := actualSelectedPositive vec gram
  real := kin.real
  bounded := actualSelectedBounded vec gram
  null_star := kin.null_star
  null_rot := kin.null_rot
  star_star := kin.star_star
  star_rot := kin.star_rot
  bound := actualSelectedEnergyBound vec gram energy

/-- Exact continuation of the SAME selected G, by #2197 receiver.
No separate free reconstruction or sector-dependent field
normalization. The native logical implication is independent of
the later actual lattice proof of the physical source operands. -/
theorem actualSelectedWightmanReconstruction (o : Ops V) (G : Points V)
    (vec : Word V→H) (kin : ActualSelectedKinematics o G)
    (gram : ActualSelectedGram o G vec)
    (energy : ActualSelectedEnergySource o G vec) :
    ∃ T : Theory V,Wightman o T ∧ Regular T ∧ Continues T G ∧
      ∀ v,IsNull G v→∀ f,T.field v f=0 :=
  reconstruction V o G (actualSelectedEuclidean o G vec kin gram energy)

end
end TargetReconstruction.Reconstruction.ActualSelected
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualPastReality
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSelectedEuclidean
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSelectedWightmanReconstruction
