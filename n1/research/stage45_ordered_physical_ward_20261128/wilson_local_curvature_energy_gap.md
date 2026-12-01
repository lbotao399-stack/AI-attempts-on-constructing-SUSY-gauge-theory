# A local curvature-energy criterion for the shifted Wilson gap

Use the original thermal Wilson operator with arbitrary real
compact fundamental links. For each plaquette put
\(\delta_p=\|I-\operatorname{Ad}U_p\|\). Wilson and Dirac
normalizations are as in [the low-window estimate](wilson_low_window_covariant_heat.md).
There are fixed positive constants \(c,C,\epsilon_0\) such that,
if every box of side \(CL\) has
\(\sum_{p\ {\rm in\ the\ box}}\delta_p^2\le\epsilon_0^2\),
then at \(m\in[-1/2,1/2]\),
\[
   (\gamma_5D_W)^2
       \succeq m^2 I+c W-C\epsilon_0 L^{-2} I.              \tag{1}
\]
Take \(1\le L\le c N_{\min}\), where the shortest
period \(N_{\min}\) is in fine lattice units.
The box condition uses the original plaquettes of
the lifted cover. Thus every zero at
\(|m| L\ge C\sqrt{\epsilon_0}\) is excluded, even
without a pointwise \(O(m^2)\) curvature bound.
On the logarithmic shifted mass scale, a true zero
requires a fixed positive total curvature energy
in at least one box of side \(O(1/|m|)\).
This is a deterministic statement. It does not set the
probability of such a box in the original signed law.

## A form-valued Wilson commutator estimate

Let \(T_\mu\) be the original unitary covariant shift including
the temporal seam. Put
\[
 C_\mu=(T_\mu-T_\mu^\dagger)/2,\qquad
 W_\mu=I-(T_\mu+T_\mu^\dagger)/2,\qquad
 D_\mu=T_\mu-I .
\]
Then \(K=\sum_\mu\gamma_\mu C_\mu\),
\(W=\sum_\mu W_\mu\), and \(W_\mu=D_\mu^\dagger D_\mu/2\).
For each fixed direction unitarity gives
\(W_\mu^2+C_\mu^\dagger C_\mu=2W_\mu\).
Every commutator of two shifts in different directions
is an actual parallel transport times the adjoint defect
of one elementary plaquette, with shifts of its
basepoint as dictated by the two words. Seam signs
have modulus one and cancel in the elementary comparison.
Hence for a bounded number of such shifts before or
after the commutator, its quadratic form in a vector
\(\psi\) has absolute value bounded by a fixed multiple of
\[
  \sum_p\delta_p\sum_{x\in p^{+}}\|\psi_x\|^2 .              \tag{2}
\]
Here \(p^+\) consists of the sites at distance at most eight
from any of the original vertices. This more than covers
the products of up to two shifts used below. This follows termwise from
\(2\|\psi_x\|\|\psi_y\|\le\|\psi_x\|^2+\|\psi_y\|^2\)
and unitarity of the actual transports.

For \(\mu\ne\nu\), commute \(D_\mu\) past \(D_\nu^\dagger\)
in \(4W_\mu W_\nu\). The first term is
\(D_\mu^\dagger D_\nu^\dagger D_\mu D_\nu\).
Turn \(D_\mu D_\nu\) into \(D_\nu D_\mu\) plus its
commutator. The first part is the positive
\((D_\nu D_\mu)^\dagger(D_\nu D_\mu)\).
Each error has the form (2), including the term with
\([D_\mu,D_\nu^\dagger]\). The real quadratic form of
\(W_\mu W_\nu+W_\nu W_\mu\) is therefore bounded below
by minus a fixed multiple of (2).
The Clifford anticommutation identity gives
\[
 K^\dagger K
 =\sum_\mu C_\mu^\dagger C_\mu
       -\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[C_\mu,C_\nu].
\]
The cross part and \([W,K]\) again cost (2). Summing
the exact same-direction identities in
\[
 H^2=D_W^\dagger D_W=(m+W)^2+K^\dagger K+[W,K]
\]
gives the form inequality
\[
 H^2\succeq
       m^2I+2(1+m)W-42\,V_\delta,\qquad
 V_\delta(x)=\sum_{p:\,x\in p^+}\delta_p .                  \tag{3}
\]
The bound \(42\) counts the absolute monomial
weights for the six kinetic cross terms, the twelve
Wilson--kinetic commutators and the six Wilson
pairs. The first two have weights one per term.
For each Wilson pair the two displayed commutator
errors have total weights one each after the factor
\(1/4\) is included, and adding the adjoint doubles
this to four. The potential is scalar multiplication
on the full field. All positions, signs and path factors in
the form estimate are the original ones.

## Local critical-exponent absorption

For a vector supported inside a finite lifted box put
\(f_x=\|\psi_x\|\). The inequality
\(|f_x-f_y|\le\|\psi_x-\operatorname{Ad}U_{xy}\psi_y\|\)
holds on each bond, including its thermal sign. Extend
\(f\) by zero on the cover and interpolate on the
standard unit simplices of \(\mathbb R^4\).
Nonnegative barycentric interpolation bounds its
fourth integral below by a fixed multiple of
\(\sum_x f_x^4\). Its gradient energy is bounded
above by the nearest-neighbor square differences,
using a bounded sequence of edges for each
simplicial diagonal. The four-dimensional Sobolev
inequality gives \(\|\psi\|_4^2\le C\langle\psi,W\psi\rangle\)
for this lifted box vector. Thus
\[
 \langle\psi,V_\delta\psi\rangle
 \le C\|V_\delta\|_{\ell^2(\operatorname{supp}\psi)}
                                     \langle\psi,W\psi\rangle .
\]
Each potential square summed on a box is bounded
by a multiple of the sum of the surrounding
\(\delta_p^2\), by fixed incidence.

Choose a real bounded-overlap partition
\(\sum_i \chi_i^2=1\) in boxes of scale \(L\), with
\(\sum_i|\chi_i(x)-\chi_i(y)|^2\le C L^{-2}\)
on each nearest bond. Scaled bumps divided by their
square sum give such a partition. Each has a single
cover box since \(L\) is small compared with the periods.
The exact bond form of \(W\) gives
\[
 \sum_i\langle\chi_i\psi,W\chi_i\psi\rangle
       \le\langle\psi,W\psi\rangle+CL^{-2}\|\psi\|_2^2 .
\]
Apply the local Hölder bound to the individual pieces.
This yields
\[
 \langle\psi,V_\delta\psi\rangle
       \le C\epsilon_0
           \big(\langle\psi,W\psi\rangle+L^{-2}\|\psi\|_2^2\big).
\]
Taking \(\epsilon_0\) small in (3) proves (1).
No common gauge flattening is needed.

## Low eigenvectors and the actual exceptional boxes

Keep the same partition but allow some of its boxes to
fail the original energy test. Let \(\mathfrak D\) be
the union of the supports of the partition functions
of precisely those boxes. On their supports use the
uniform compact bound \(V_\delta\le C\); on the other
boxes use the proved absorption. The same argument gives
\[
 H^2\succeq m^2 I+cW-C\epsilon_0L^{-2}I
                           -C\mathbf1_{\mathfrak D}.         \tag{4}
\]
Choose \(L\) of order a sufficiently large fixed multiple
of \(1/|m|\) and let \(H\psi=\lambda\psi\) with
\(|\lambda|\le |m|/4\). Put \(f(x)=s\,d(x,\mathfrak D)\)
with \(s=c'|m|\). If \(\mathfrak D\) is empty, (1)
already excludes that eigenvector.

The matrix \(H^2\) has hopping range two and uniformly
bounded block entries. In the eigenvector identity at
weight \(e^f\), pair both orientations of every \(x,y\)
entry. Their difference from the unweighted equation
tested against \(e^{2f}\psi\) is a real form with
multiplier \(\cosh(f(x)-f(y))-1\) on
\(e^{f(x)}\psi_x,e^{f(y)}\psi_y\). The absolute form
cost is at most \(C s^2\|e^f\psi\|^2\) by bounded
incidence and \(|f(x)-f(y)|\le2s\).
Use (4) and \(f=0\) on \(\mathfrak D\), then choose
\(c'\) small. The resulting exact weighted estimate is
\[
 \|e^{c'|m|\,d(\cdot,\mathfrak D)}\psi\|
            \le \frac C{|m|}\|\mathbf1_{\mathfrak D}\psi\| .
                                                               \tag{5}
\]
This gives a gauge-invariant spatial localization test
for every near-zero eigenvector in the mass domain,
including thermal boundary signs. It neither asserts
that all exceptional boxes occur with small probability
nor supplies their joint signed source estimate.
