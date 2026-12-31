import OriginalActualFullSelectedFlagReserveIntegrated851
import Mathlib.Tactic

/-! The original ScheduleProducts(4)-(5) counterterm reentry, above
the chosen reference r_I. Actual fine child sites are Fin(L^4), no
averaging in the inherited physical column sum. The only inverse child
factor is on the lifted field reading, exactly as (4). The primitive
transport is Columns(6) in the common physically transported frame;
the returned connected source is the literal selected component, not
a freely refitted coefficient. This theorem proves the exact reentry
identity conditional on that primitive source transport. -/
namespace XuGap.ActualColumnCountertermReentry851
open scoped BigOperators
noncomputable section
variable {V V' E E' : Type*}
 [AddCommGroup V][Module ℂ V] [AddCommGroup V'][Module ℂ V']
 [AddCommGroup E][Module ℂ E] [AddCommGroup E'][Module ℂ E']
variable (L:ℕ)
def actualChildReading (M:V'≃ₗ[ℂ]V)(v z:V):V':=
  ((L^4:ℕ):ℂ)⁻¹ • M.symm (v-z)

theorem actualColumnTransportSum
    (hL:0<L)(M:V'≃ₗ[ℂ]V)(D:V→ₗ[ℂ]E)
    (Dchild:Fin (L^4)→V'→ₗ[ℂ]E')(Tchild:Fin (L^4)→E'→ₗ[ℂ]E)
    (hColumn:∀u w,Tchild u (Dchild u w)=D (M w))(v z:V):
    (∑u:Fin (L^4),Tchild u (Dchild u (actualChildReading L M v z)))=D (v-z):=by
  simp_rw [hColumn,actualChildReading,map_smul,LinearEquiv.apply_symm_apply]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul,mul_inv_cancel₀,one_smul]
  exact_mod_cast pow_ne_zero 4 (Nat.ne_of_gt hL)

theorem actualOriginalCountertermReentry
    (hL:0<L)(M:V'≃ₗ[ℂ]V)(D:V→ₗ[ℂ]E)
    (Dchild:Fin (L^4)→V'→ₗ[ℂ]E')(Tchild:Fin (L^4)→E'→ₗ[ℂ]E)
    (hColumn:∀u w,Tchild u (Dchild u w)=D (M w))
    (Qchild:Fin (L^4)→E')(N:E)(v z:V):
    let A:=(∑u,Tchild u (Qchild u))+N
    let Q:=A-D z
    Q+D v=(∑u,Tchild u (Qchild u+Dchild u (actualChildReading L M v z)))+N:=by
  dsimp
  simp_rw [map_add]
  rw [Finset.sum_add_distrib,actualColumnTransportSum L hL M D Dchild Tchild hColumn,
      map_sub]
  abel

end
end XuGap.ActualColumnCountertermReentry851
#print axioms XuGap.ActualColumnCountertermReentry851.actualColumnTransportSum
#print axioms XuGap.ActualColumnCountertermReentry851.actualOriginalCountertermReentry
