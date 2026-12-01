# Local soft high-travel EOM split and the exact half-norm target

This refines x3_supported_chebyshev_eom_quotient.md on the original AP
Wilson–Majorana regulator. The hard time-local spatial projector
in that note sees a full spatial slice. Its replacement below has
**polylogarithmic support in all four fine coordinates** and retains
both temporal spin hops and the native full clover source. The bound
on the resulting physical normalized AP half-norm is isolated, not
deduced from a raw vector estimate. No pointwise Pfaffian positivity
is assumed at the pole.

## 1. Soft split of the original bounded spatial block

Use \(D=B-U_t\) with the original block diagonal spatial
\(B=(1+m)I+D_s\), \(\operatorname{Re}B=(1+m)I+W_s\),
and original two opposite complementary temporal spin shifts \(U_t\).
Restrict \(|m|\le M/\beta\) with fixed M; this includes the
near-pole bare scale, without assuming tuning. Let \(Q_s=BB^\dagger\)
on each spatial slice. It satisfies
\(\operatorname{spec}Q_s\subset[\frac14,L_0]\) with fixed \(L_0>1\)
for all large N on every gauge field. Choose \(\kappa>0\),
\(s=1+\kappa/\beta\), \(s_+=1+2\kappa/\beta\), and
\[
 g(x)=\{1+\exp[-d_\beta(x-s^2)]\}^{-1},\qquad
                d_\beta=C_P\beta\log N.
\]
For a fixed desired polynomial accuracy \(N^{-P}\), there is a real
polynomial \(p_n\) of degree \(n=O_P(\beta(\log N)^2)\) with
\[
 \max_{x\in[1/4,L_0]}|p_n(x)-g(x)/x|\le N^{-P}.
 \tag{1}
\]
To see it, take an affine image of a Bernstein ellipse on the
interval with parameter \(1+c/d_\beta\), for sufficiently small
fixed c. Its real part stays above \(1/8\), and its maximum
imaginary part is at most \(\pi/(4d_\beta)\). The factor
\(\exp[-d_\beta(z-s^2)]\) has nonnegative real part there, so
\(|g(z)|\le1\), and \(|1/z|\le8\). The Laurent Cauchy estimate
on the Joukowski circle bounds the Chebyshev series tail by
\(C d_\beta\exp(-c' n/d_\beta)\). Take n as specified with a
large enough constant. Coefficients are real because the
function is real on its real interval.

Define the **exact polynomial** gauge block \(X=B^\dagger p_n(Q_s)\),
\(Y=I-BX=I-Q_s p_n(Q_s)\), and \(H=U_tX\). With
\(\sigma=\sqrt x\) and (1), the singular-basis expression for
X has norm at most \(\max_\sigma g(\sigma^2)/\sigma+O(N^{-P})\).
For \(\sigma\ge s\) the first factor is at most \(1/s\); for
\(\sigma<s\) it is at most \(1/[2(1-M/\beta)]\), eventually
strictly below \(1/s\). Therefore for \(P>0\) and sufficiently
large N,
\[
 \|X\|,\|H\|\le q:=1-\kappa/(3\beta)<1,\qquad
 \|Y\|\le 1+C N^{-P}.
 \tag{2}
\]
The sign of \(m\) is not used in this contraction except for
the stated lower bound on spatial singular values. Meanwhile
\(s_+^2-s^2\ge2\kappa/\beta\). Taking \(C_P\) sufficiently
large ensures that, on \(\sigma\ge s_+\),
\[
 \|Y\,\mathbf1_{Q_s\ge s_+^2}\|\le C N^{-P}.
 \tag{3}
\]
The exact Y is not a projector. Its upper singular leakage
in (3) is small, while Y itself has finite spatial support.

## 2. Actual native time/spatial support and EOM

For the original row \(v(U)\) of one local linear clover source
write \(y=C^{-1}v\) as before, where C is unitary local charge
conjugation. The identity
\[
 I=DX+Y+H
\]
holds without assuming invertibility of D. Iterating on the
retained H only gives the exact EOM decomposition
\[
 v=C\sum_{j=0}^{k-1}YH^j y+C H^k y
      + A\sum_{j=0}^{k-1}XH^j y,\qquad A=CD .
 \tag{4}
\]
Both part rows are honest gauge-dependent linear native Berezin
sources. Every X acts within one spatial slice with range \(2n+1\);
the temporal shift U_t spans one step. Every Y lies at its
assigned slice with range \(2n+2\). Consequently a point-centered
original finite-width source generates a box of temporal radius
\(O(k)\) and spatial radius \(O(k(n+1))\), including all
gauge links used by the path coefficients. When
\(k=\lceil C_Q\beta\log N\rceil\), the two radii are respectively
\(O(\beta\log N)\) and \(O(\beta^2(\log N)^3)\), and the
entire mark stays strictly in its original half for compact
physical supports distant from both cuts. There is no wrap.
The opposite orientation is the canonical reflected row with
the original AP transport, not a changed temporal boundary
condition. Gauge covariance is that of the actual B and U_t
(polynomials of closed/in-slice covariant matrices); no gauge
projection is relaxed.

For the high row \(h=C H^k y\) choose \(C_Q\) so that by (2)
\(\|h\|\le N^{-Q}\|v\|\) on every field. The corresponding low
row has \(\ell^2\) norm \(O(\beta)\|v\|\), and on its Dirac
coefficient the spatial singular leakage above \(s_+\) is
\(O(\beta N^{-P})\|v\|\) by (3). These are raw row bounds.
On the actual AP reflected Gram, the original row is
equivalent to the sum of the two parts in (4): the difference
is \(Aw\) with its true contact, absent for supports separated
from the reflected box. Thus this is a strict-half EOM
equivalence for the full original source including both
electric orientations. It is not a projection of the actual
physical Hilbert space to Euclidean spatial singular vectors.

## 3. Exact conditional cofactor quantity which pays the half-norm

For a point-centered high mark and its reflected pair, let
\({\cal B}\) be the two reflected gauge boxes encompassing
their full paths. Denote the disjoint fine Berezin label sets
inside them by \(S_+,S_-\). At fixed gauge links in \({\cal B}\),
integrate all other original gauge links **before taking
absolute values**. Define the rectangular cofactor density
(on both actual source orientations)
\[
 {\mathcal C}_{\cal B}(U_{\cal B})
 = Z^{-1}\int e^{-\beta E(U)}
       \mathbf1_{S_-}\mathscr C(CD(U))\mathbf1_{S_+}\,
                                               dU_{{\cal B}^c}.
\]
Here \(\mathscr C\) is the genuine undivided two-source
cofactor; the orientation/conjugation convention can be
put in the reflected row. Integrating the entire outside
complement is crucial: this is a signed rectangular kernel
on two truly local boxes, not a normalized rank or mean of
\(|\operatorname{Pf}|\). Set
\[
 M_{\cal B}=\int \|{\mathcal C}_{\cal B}(U_{\cal B})\|_{\rm op}
                                                       dU_{\cal B}.
\]
For the actual normalized AP half-norm \(\|h\|_{\rm AP}\)
of the corresponding native odd insertion, positivity and
the exact cofactor integral give
\[
       0\le \|F(h)\|_{\rm AP}^2
         \le N^{-2Q}\,\sup_U\|v(U)\|^2\,M_{\cal B}.            \tag{5}
\]
This is a bound on the **physical** half-amplitude after
taking the square, not control of a merely raw row quantity.
Condition only on gauge links; there is no division by
a conditional Pfaffian. The other genuine source row
can substitute for the reflected high row, with
\(N^{-Q}\) instead of \(N^{-2Q}\). Singular histories are
included by the cofactor at fixed fields. In either case
the test size reference is exact Z. In particular
\(M_{\cal B}\le Z^{-1}\int e^{-\beta E}F_1\), but there is no
need to use this global and possibly worse upper bound.

If, in the actual near-pole normalized law, one can prove a
uniform \(M_{\cal B}\le C N^u\) (for these boxes and all
translates in the compact tests) and local \(\|v\|\le C N^\Delta\),
take \(Q>\Delta+u/2\) to remove the high row in the
physical AP norm. The estimate on \(M_{\cal B}\) must hold
for the chosen fixed constants in k and n; a bound with
u growing at least as \(2Q\) would not suffice.
Physical spacetime smearing \(a^4\sum_x f(x)\) then preserves
decay by the triangle inequality on the same reflected
Hilbert Gram and bounded total Riemann weights. The low part
can subsequently be tested against a normalized native
trial at the same cutoff, with high leakage controlled by
Cauchy–Schwarz. A matched positive lower for that retained
low mark would transfer to the actual original norm with
the same physical normalization.

## 4. Why the plan is not yet closed, and the first viable alternative

Markwise Gaussian or time-slice kinetic boundedness does not
establish \(M_{\cal B}\) or (5) with a useful bound. In a
monotone chronological path, a product of slice multipliers
can be inserted one time at a time. Here H^k contains paths
that revisit the same earlier slice depending on later
spin branches; their deterministic contraction uses cancellation
at the full spatial/time row level. To rewrite as chronological
operator products and triangle bound the branches loses the
\(q^k\) gain: simple expansion costs up to \(2^k\) temporal
direction histories already before the spatial paths, whereas
\(q^k=e^{-O(k/\beta)}\). This is a failure of that proof method,
not an example proving blow-up of the actual half-norm.
Likewise bounding absolute values before outside gauge
integration returns the already insufficient global
\(\log(F_1/Z)=o(N^4)\) rate (no power suppression from
\(k=O(\beta\log N)\)). Nothing here shows the conditional
cofactor has polynomial total variation.

The first specific alternative is to directly compare the
**two source-rooted conditional gauge boxes** after integrating
their common positive-time complement, retaining the charged
and uncharged blocks allowed by the exact canonical Gauss
projection and the full EOM/source contact algebra. A
bound on only the actual mixed matrix element against one
bounded reflected trial, rather than total variation in all
rows, is sufficient for a lower. The present result gives
an explicit local supported insertion and small raw tail
on which such a rooted normalized estimate can be attempted.
No uniform near-pole AP half-norm, positive low norm, or
X3 gate closure is asserted.

**Actual control on the verified side of the threshold.** On the
compatible cubic \([-b/\beta,+b/\beta]\) interval for fixed
\(b<b_{\rm pole}\), the validated extension in
x3_b08_full_tube_odd_source_vanishing.md gives the exact
\(Z^{-1}\int e^{-\beta E}F_1\le C\beta\); hence (5) really pays
the physical AP high half-norm there for any prescribed
polynomial field rescaling. This uses the same complete source
and validates the normalization of the test. That interval also
has the zero physical odd limit, so this check does not give
a lower bound on the retained low mark at near-pole mass.
