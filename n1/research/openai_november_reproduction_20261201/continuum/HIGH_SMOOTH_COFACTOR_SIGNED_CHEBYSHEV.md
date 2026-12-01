# Smooth high cofactor: exact signed finite-source expansion and unchanged-transfer obstruction

Let \(D=D_W(U)\) be the actual adjoint Wilson operator with its
thermal AP seam, \(H=\gamma_5D=H^\dagger\), and let \(p(U)\) be
the original oriented Majorana Pfaffian. Work at the actual signed
\(Z=\int e^{-S_W}p=\operatorname{Tr}_{\rm phys}T^N\).
No state or hopping pole is changed in the following exact source
expansion. Source clovers below include every electric and magnetic
component with their original spin contractions.

## Valence rewriting is not a positive same-transfer source identity

The elementary resolvent computation is
\[
 D^\dagger(DD^\dagger+\eta^2)^{-1}
   =\frac{H}{H^2+\eta^2}\gamma_5
   =\tfrac12[(D+i\eta\gamma_5)^{-1}+(D-i\eta\gamma_5)^{-1}].
\]
This does not simultaneously change the signed sea Pfaffian.
A positive transfer proof for an unrelated twisted determinant
has not established the original partially quenched quantity.
Even in a free single spatial Fourier mode a generic such filter
cannot be represented by substituting a different fixed canonical
operator on the unchanged positive transfer.

For a precise check take spatial zero mode, \(a=1+m>1\), and
denote \(P_\pm=(1\pm\gamma_0)/2\). The dimensionless Wilson
denominator is \(a^2+1-2a\cos p_0+\eta^2\), the numerator
\(a-P_+e^{ip_0}-P_-e^{-ip_0}\). Put
\[
 0<r=e^{-E_\eta}<1,\quad r+r^{-1}=(a^2+1+\eta^2)/a.
\]
The scalar AP kernel is
\[
 G(t)=(r^t-r^{N-t})/[a(r^{-1}-r)(1+r^N)]\quad (0\le t\le N).
\]
At separated \(0<t<N\) the gamma-zero multiplied high propagator
has the two arcs
\[
 \gamma_0 S_\eta(t)=
 \frac{
 r^t[(a-r)P_++(r^{-1}-a)P_-]
 +r^{N-t}[(r^{-1}-a)P_++(a-r)P_-]}
 {a(r^{-1}-r)(1+r^N)} .
\]
In particular it is a positive folded spin matrix in this fixture,
and the two residues are nonzero when \(\eta>0\). Positivity does
**not** identify the transfer. For example \(a=5/4,\ \eta^2=7/48\)
give \(r=2/3\), whereas the unchanged free one-spatial-mode Fock
eigenvalue ratios are powers of \(4/5\) (including the identity).
Their separation follows exactly from prime factorization.
At fixed finite one-mode Hilbert space, time-ordered correlations
of fixed marks are finite sums of powers of these original ratios
and their inverses. On an interval at least as long as the number
of distinct such ratios plus two, the Vandermonde determinant
excludes representing the two new arcs by those ratios. Equivalently
apply the transfer recurrence whose polynomial has all original
ratios as roots. This is a counterexample to a **general
unchanged-transfer operator identity**, not to boundedness of the
actual gauge-integrated clover correlator. At a flat gauge
background the complete clover could vanish; the test is of the
claimed filtration of the fermion kernel before dressing by the
appropriate sources.

## Same-source signed Chebyshev reduction

Use a uniform \(\Lambda\ge\|H\|\) on all compact gauge backgrounds,
for example \(\Lambda=|m+4|+8\) in the original projector-hop
convention. Set \(r_\eta=\exp[-\operatorname{arsinh}(\eta/\Lambda)]\).
The exact uniform operator expansion is
\[
 \frac{H}{H^2+\eta^2}
 =\frac{2}{\sqrt{\Lambda^2+\eta^2}}
  \sum_{k\ge0}(-1)^k r_\eta^{2k+1} T_{2k+1}(H/\Lambda).
 \tag{1}
\]
It follows by taking the half-sum of scalar resolvents at
\(\pm i\eta/\Lambda\) in their geometric Chebyshev series.
Each \(T_n(H/\Lambda)\) is selfadjoint with norm at most one for
every U, gauge covariant, and of range at most n in the fine
nearest-neighbor graph (including the AP seam). For a fixed pair
of source sites x,y, its block is identically zero when
\(n<\operatorname{dist}(x,y)\); with split sources use their
actual enlarged supports. If the original readout sums an entire
spatial sheet, the temporal separation is still a lower bound
for every term, without paying a mismatch of fermion seams.

Define \(a_n\) before taking any absolute value by inserting
\(p(U)T_n(H/\Lambda)\gamma_5\) between the complete prescribed
root and spectator clovers, including the actual normalization
and spin projections of the desired readout, then integrate
against \(e^{-S_W}/Z\). These \(a_n\) are exact finite source
observables with an operational representation in the *original*
Majorana integral: replace the geometric endpoint by the
transported linear combination \(T_n(H/\Lambda)\gamma_5
D_W\lambda\), then use the ordinary undivided Majorana EOM
identity with the other \(\lambda\)-source. This produces the
ordinary charge matrix on the spectator side in the declared
Majorana convention, or its inverse when switching barred to
unbarred. At fixed U the coefficients of the transport are
independent of the Grassmann variables; every ordered additional
Majorana source generates its usual Berezin derivative in this
step. No \(|p|\) or inverse gauge-field normalization is used.
If the other source itself has several gluinos, the full EOM
contacts must still be kept compatibly; the simple two-point
coefficient is the one displayed here.

At every finite lattice, (1) therefore gives the exact signed
filtered readout
\[
 \mathcal H_\eta
 =\frac{2}{\sqrt{\Lambda^2+\eta^2}}
       \sum_{2k+1\ge d}(-1)^k r_\eta^{2k+1}a_{2k+1},
 \quad d=\operatorname{dist}(\mathrm{supports}).
\]
Absolute series convergence at fixed finite lattice follows
from the norm bound and integrability of the finite polynomial
and gauge domain; no uniform estimate of \(\int |p|/Z\) is used.
A sufficient genuine **signed** divisor-free input is the
rooted EOM source bound
\[
 |a_n|\le C\,S_{\rm actual}(1+n)^b
\]
with \(\mathit{actual}\ S_{\rm actual}>0\) the original complete
source normalization, uniform along the selected history.
For integer \(b\ge0\) this gives
\[
 \frac{|\mathcal H_\eta|}{S_{\rm actual}}
 \le
 \frac{C_b}{\sqrt{\Lambda^2+\eta^2}}\,
 e^{-d\operatorname{arsinh}(\eta/\Lambda)}
 \left[\frac{(1+d)^b}{1-r_\eta}
           +\frac{1}{(1-r_\eta)^{b+1}}\right].
\]
For the tail, bound \((d+1+j)^b\le C_b[(d+1)^b+j^b]\);
the standard power-geometric sum follows by differentiating
\((1-r)^{-1}\). Consequently one needs transport moments in
the original signed source law, not individual gauge inverse
moments. A crude bound \(e^{c n}\) obtained by summing all
local paths is not adequate at small \(\eta\), since it defeats
the exact Chebyshev decay rate. The difficulty is to control the
entire gauge-covariant polynomial **as one operator**, across
the many time slices in its dressed support. Neither one-slice
positive transfer bounds nor finite source coefficient identities
currently give that bound. This is an exact reduction and a
finite failure test for one proposed shortcut, not an estimate
at the near-pole physical cap or a score change.
