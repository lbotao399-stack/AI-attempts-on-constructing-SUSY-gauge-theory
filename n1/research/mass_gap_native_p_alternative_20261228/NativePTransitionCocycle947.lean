import XuGap.NativePTransitions947
namespace XuGap.NativePTransitionCocycle947
noncomputable section
open XuGap.NativePTransitions947

section Group
variable {G:Type*} [Group G]

/-- Exact central commutator relation to arbitrary integer powers,
not just a finite table of winding signs. -/
theorem central_commutator_zpow (a b c:G) (hc:∀ u,Commute c u)
    (hab:a*b=c*(b*a)) (i j:ℤ):
    a^i*b^j=c^(i*j)*(b^j*a^i):=by
  have h:SemiconjBy a b (c*b):=by
    change a*b=(c*b)*a
    simpa [mul_assoc] using hab
  have h1:=h.zpow_right j
  change a*b^j=(c*b)^j*a at h1
  rw [(hc b).mul_zpow] at h1
  have hswap : SemiconjBy (b^j) a (c^(-j)*a):=by
    change b^j*a=(c^(-j)*a)*b^j
    calc
      _=(c^j)⁻¹*(c^j*b^j*a):=by group
      _=(c^j)⁻¹*(a*b^j):=by rw [←h1]
      _=_:=by rw [zpow_neg]; group
  have h2:=hswap.zpow_right i
  change b^j*a^i=(c^(-j)*a)^i*b^j at h2
  rw [((hc a).zpow_left (-j)).mul_zpow] at h2
  calc
    a^i*b^j=((c^(-j))^i)⁻¹*(((c^(-j))^i)*a^i*b^j):=by group
    _=((c^(-j))^i)⁻¹*(b^j*a^i):=by rw [←h2]
    _=_:=by rw [←zpow_mul,←zpow_neg]; congr 2; ring
end Group

theorem gamma_cocycle (k l:Shift):gamma k*gamma l=centralMinus^(k 0*l 1)*gamma (k+l):=by
  unfold gamma
  have h:=central_commutator_zpow gamma1 gamma2 centralMinus centralMinus_central gamma_anti (k 0) (l 1)
  calc
    _=gamma2^(k 1)*(gamma1^(k 0)*gamma2^(l 1))*gamma1^(l 0):=by group
    _=gamma2^(k 1)*(centralMinus^(k 0*l 1)*(gamma2^(l 1)*gamma1^(k 0)))*gamma1^(l 0):=by rw [h]
    _=centralMinus^(k 0*l 1)*(gamma2^(k 1)*gamma2^(l 1))*(gamma1^(k 0)*gamma1^(l 0)):=by
      have hh := ((show Commute centralMinus (gamma2^(k 1)) from centralMinus_central _).zpow_left (k 0*l 1)).eq
      rw [←mul_assoc (gamma2^(k 1)),←hh]
      group
    _=_:=by rw [←zpow_add,←zpow_add]; simp [Pi.add_apply,mul_assoc]

theorem gamma_sign_central (k l:Shift) (u:U):
    centralMinus^(k 0*l 1)*u=u*centralMinus^(k 0*l 1):=
  ((show Commute centralMinus u from centralMinus_central u).zpow_left _).eq

end
end XuGap.NativePTransitionCocycle947
#print axioms XuGap.NativePTransitionCocycle947.central_commutator_zpow
#print axioms XuGap.NativePTransitionCocycle947.gamma_cocycle
#print axioms XuGap.NativePTransitionCocycle947.gamma_sign_central
