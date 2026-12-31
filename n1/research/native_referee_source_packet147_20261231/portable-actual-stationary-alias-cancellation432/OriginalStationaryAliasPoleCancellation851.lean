import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

/-! Original November (8.17)--(8.18) stationary column A0.
The input principal covariance components are L^2 g_i/s and
G_coarse=Ghat/s. The total scalar denominator for E is L^2 v/s.
Clear the output s before claiming analyticity. The formulas
are scalar entries, not the full weighted Fourier assembly. -/
namespace XuGap.OriginalStationaryAliasPoleCancellation851
variable {K:Type*}[Field K]

theorem principalColumnC (L b bs e es g G s R:K)
    (hL:L≠0)(hb:b≠0)(hG:G≠0)(hs:s≠0)
    (hGsplit:G=b*bs*e*es*g/L^2+s*R):
    (L^4)⁻¹*bs*(L^2*g/s)*e*es/(G/s)=
      b⁻¹*(1-s*R/G):=by
  field_simp
  rw [hGsplit]
  field_simp
  ring1

theorem principalColumnE (L b bs g v s Sh:K)
    (hL:L≠0)(hb:b≠0)(hv:v≠0)(hs:s≠0)
    (hVsplit:v=b*bs*g+(s/L^2)*Sh):
    bs*(L^2*g/s)/(L^2*v/s)=b⁻¹*(1-s*Sh/(L^2*v)):=by
  field_simp
  rw [hVsplit]
  field_simp
  ring1

theorem principalColumnDifference (L b G v s R Sh:K):
    b⁻¹*(1-s*Sh/(L^2*v))-b⁻¹*(1-s*R/G)=
      s*(b⁻¹*(R/G-Sh/(L^2*v))):=by
  ring1

theorem nonprincipalColumnDifference (L bs Gl Gstar ei es G v s:K)
    (hL:L≠0)(hG:G≠0)(hv:v≠0)(hs:s≠0):
    bs*Gstar/(L^2*v/s)-(L^4)⁻¹*bs*Gl*ei*es/(G/s)=
      s*(bs*(Gstar/(L^2*v)-(L^4)⁻¹*Gl*ei*es/G)):=by
  field_simp

theorem principalStationaryHarmonic (L:K)(hL:L≠0):
    (L^2)⁻¹*1*(1*L)/1=L⁻¹:=by
  field_simp

end XuGap.OriginalStationaryAliasPoleCancellation851
#print axioms XuGap.OriginalStationaryAliasPoleCancellation851.principalColumnC
#print axioms XuGap.OriginalStationaryAliasPoleCancellation851.principalColumnE
#print axioms XuGap.OriginalStationaryAliasPoleCancellation851.principalColumnDifference
#print axioms XuGap.OriginalStationaryAliasPoleCancellation851.nonprincipalColumnDifference
#print axioms XuGap.OriginalStationaryAliasPoleCancellation851.principalStationaryHarmonic
