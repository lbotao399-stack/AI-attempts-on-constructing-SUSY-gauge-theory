# A necessary near-threshold delocalized source overlap, with the original cofactor law

Use the actual one-Majorana Wilson path integral at its chosen real mass,
spin seams and \(\beta\), with original AP physical denominator \(Z>0\).
No positivity of the signed fixed-field Pfaffian is presumed. This
packet concerns **two genuine linear odd local sources**, for example a
positive-time smeared full clover–gluino source and its canonical
reflected adjoint in [#268's dictionary](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md).
Both electric orientations and magnetic leaves are retained. They
modify the spatial and gauge-dependent source rows, not their literal
linear Berezin degree. No coincident clamp or charge contact has been
replaced. General higher-degree Ward words are not claimed: splitting
an individual Wick pair in a many-pair minor would need a separate
antisymmetrized cofactor argument at singular fields.

## 1. Exact finite-range split and exponentially small high residual

Write \(A=CD\) for the original skew Majorana precision. \(C\) is a
local unitary in the canonical convention; let \(B\) bound the original
operator norm of \(A\) uniformly on the mass cap. Let the Berezin
supports \(S,S'\) be separated by torus graph distance \(d\), and set
\(J=\lfloor d/2\rfloor\ge1\). Gauge and seam factors in the hopping
units have norm one. For \(0<\Lambda<B\), put
\[
 r_J(x)=
 \frac{\mathsf T_J((B^2+\Lambda^2-2x)/(B^2-\Lambda^2))}
      {\mathsf T_J((B^2+\Lambda^2)/(B^2-\Lambda^2))},
 \qquad p_J(x)=\frac{1-r_J(x)}{x},
\]
where \(\mathsf T_J\) is the Chebyshev polynomial of the first kind.
The quotient is a polynomial of degree \(J-1\), since \(r_J(0)=1\).
Furthermore
\[
 0\le r_J(x)\le1\quad(0\le x\le\Lambda^2),\qquad
 |r_J(x)|\le 2\exp[-2J\,\operatorname{arctanh}(\Lambda/B)]
             \le2e^{-2J\Lambda/B}\quad(\Lambda^2\le x\le B^2).
 \tag{1}
\]
Indeed the endpoint transform sends the high interval to [-1,1],
and the value of arcosh at x=0 is \(2\operatorname{arctanh}(\Lambda/B)\).
The polynomial is minimax in sup norm on the given high interval
among degree ≤ J polynomials with value 1 at zero: a strictly
better polynomial would give an alternating sign difference at
the J+1 Chebyshev extrema and an additional common zero at zero,
impossible for degree J. Sharp here means the approximation step,
not a claimed optimal physical low-energy criterion.

On invertible fields,
\[
 A^{-1}=A^\dagger p_J(AA^\dagger)
              +A^{-1}r_J(AA^\dagger).
\]
The first operator has range at most \(2J-1\), strictly less than
\(d\), so its matrix element between the two actual source supports
is identically zero, even before gauge averaging. This is stronger
than the smooth-resolvent split: the short contribution is exactly
zero there and high singular contamination has exponential rather
than polynomial cutoff suppression.

The fieldwise degree-two coefficient \(\mathscr C(A)\) is the
**undivided oriented cofactor** (sign fixed by original Berezin
ordering), polynomial in original entries and equal to
\(\operatorname{Pf}(A)A^{-1}\) up to the common source sign on
invertible fields. Multiplying the identity by the actual Pfaffian
gives
\[
 \mathscr C(A)
 =\operatorname{Pf}(A)A^\dagger p_J(AA^\dagger)
           +\mathscr C(A)r_J(AA^\dagger),
 \tag{2}
\]
with the same source sign on both sides, extended **by polynomial
continuity** to all fields. This defines the residual with no
inverse at zero. In a unitary skew-Takagi frame \(A=U(\oplus_h
s_h I_{\rm skew})U^T\), \(\mathscr C(A)\) is
\(\bar U(\oplus_h \zeta\,w_h I_{\rm skew}^{-1})U^\dagger\)
where \(w_h=\prod_{\ell\ne h}s_\ell\) and \(|\zeta|=1\); at repeated
zeros these products are literal, not quotients. The residual
multiplies block h by \(r_J(s_h^2)\), including value 1 on
a zero pair. Finite particle number makes the formula valid
also if several singular values equal the threshold; define
the low projector with ≤ and the high projector with >.
The total residual is continuous; it is not required that the
two hard projected pieces are separately continuous at a
threshold crossing.

## 2. Two-end localization on the true cofactor scale

Let \(u(U),v(U)\) be the original complex source rows, including
physical smearing and identical prescribed operator renormalization,
with the literal pairing \(u^T\mathscr C v\).
Let \(P_\Lambda=1_{AA^\dagger\le\Lambda^2}\), and
\(F_1(A)=\max_h w_h\), the actual undivided complementary comass.
The skew-Takagi form shows that the low term only uses
\(P_\Lambda u,P_\Lambda v\), both on the same singular pairs:
\[
 |u^T\mathscr C r_J(AA^\dagger)P_\Lambda v|
      \le F_1\|P_\Lambda u\|\,\|P_\Lambda v\|.
\]
The high piece is at most \(2e^{-2J\Lambda/B}F_1\|u\|\|v\|\).
For a more informative form one can replace the low bound by
\[
 \sum_{s_h\le\Lambda} w_h
       \|P_h u\|\|P_h v\|,
 \tag{3}
\]
where \(P_h\) is one two-dimensional singular-pair projector in
**any fixed chosen** skew-Takagi frame; any frame at degeneracy
gives a valid upper bound, but individual pair contributions
may be basis-dependent. The full exact projected cofactor is
basis-independent. In particular unrelated low modes of u and v
do not automatically couple. Neither absolute bound discards
the requirement of signed coherent overlap for a lower bound.

Let \(\mathcal R_\Lambda\) be the integrated **oriented** low
term with the actual gauge density and division by \(Z\).
For the exact original separated source pair \(\omega(\Theta F\,F)\)
with its AP adjunction, the entire difference from
\(\mathcal R_\Lambda\) satisfies
\[
 \big|\omega(\Theta F\,F)-\mathcal R_\Lambda\big|
 \le
 2e^{-2J\Lambda/B}
 Z^{-1}\int e^{-\beta E} F_1\|u\|\|v\|.                     \tag{4}
\]
Positivity of this original reflected source norm comes from
the full transfer, not from positivity of the low cofactor
alone. Formula (4) keeps the signed normalizer and the actual
cofactor on exceptional fields. It is also valid for two
mixed linear source rows with a separated physical support;
on both reflected slots no extra odd-odd sign is imported.

For physically smeared linear clovers, do not separately sum
bounds on all index pairs. In a fixed physical four-volume
\[
 u_f(U)=a^4 \sum_x f(x)\,u_x(U)
\]
where each fine row \(u_x\) is supported on the local gluino
indices at x (more generally a bounded fixed offset set),
\(\|u_x\|\le C z_a\) uniformly for the exact gauge leaves.
Uniform overlap of the row supports gives
\(\|u_f\|\le C_f a^2 z_a\), and the analogous bound for the
reflected v. Here \(z_a\) includes the actual polynomial scale
of the field, spin coefficient and optional divided \(g^{-1}\)
clover; no free coefficient comparison or physical renormalization
assumption is used in the inequality. Thus the right hand side
of (4) is bounded by \(C_f a^4 z_a^2 M_1 e^{-2J\Lambda/B}\) with
\[
                    M_1= Z^{-1}\int e^{-\beta E}F_1.
\]
The \(a^4\) improvement is the physical Riemann-smeared
\(\ell^2\) endpoint gain, not a spurious probability factor.

## 3. A precise target at the massless candidate

At fixed physical period and fixed strictly separated test
supports, \(d\ge \delta/a-O(1)\) so \(J\asymp1/a\).
Suppose \(\log^+M_1\le g(N)\) for a proved bound on the *same*
candidate trajectory, and \(a^4z_a^2\le C a^{-p}\). A sufficient
spectral cutoff is
\[
 \Lambda = \frac{B}{2J}\big[g(N)+(p+q)\log(1/a)+O(1)\big],
 \tag{5}
\]
increasing the harmless constants if necessary, with \(q>0\)
and \(p+q>0\), provided \(\Lambda<B\). This makes (4) \(O(a^q)\).
In particular a polynomial \(M_1\) bound yields a diagnostic
band \(\Lambda=O(a\log(1/a))\), strictly smaller than a fixed
power \(a^\theta,\ 0<\theta<1\), from a regularized resolvent
split. A merely subextensive pressure bound \(g=o(N^4)\)
does not reach this window; a vanishing diagnostic window
requires \(g=o(N)\). This identifies a first actual missing
integrated cofactor estimate near the propagating threshold.

If the renormalized reflected odd norm has a nonzero limit,
(4) forces its exact signed low cofactor amplitude
\(\mathcal R_\Lambda\) to have the same nonzero limit whenever
(5) applies. In particular the positive integral of (3) divided
by the actual \(Z\) must be at least a fixed constant eventually.
This is more restrictive than the presence of low singular
values. For example, suppose each low singular pair admits a
center and both sampled source overlaps decay from that center
with uniform lattice localization length \(\ell_N\); if their
product is at most \(C\|u\|\|v\|e^{-d/\ell_N}\), the (3)
integral is bounded by \(C N^4a^4z_a^2 M_1e^{-d/\ell_N}\).
Thus with polynomial \(M_1\), uniform \(\ell_N=o(N/\log N)\)
on all contributing fields would exclude a nonzero limit.
More generally the weighted integral on fields where localization
fails must pay this deficit. This is conditional and does not
claim that such bounds or delocalization already hold near criticality.

Conversely a uniform positive real lower for the **oriented**
\(\mathcal R_\Lambda\) on one true smeared reflected norm,
together with a vanishing right hand side of (4), is a usable
nonzero X3 witness for that source. A coefficient-absolute
\(F_1\) lower bound or singular-value count by itself is not
a lower bound for \(\mathcal R_\Lambda\). An independently
established positive physical odd-transfer overlap at bounded
physical energy and nonzero continuum weight would prove the
same norm lower and therefore force the cofactor criterion,
but one must not identify a Euclidean matrix singular value
with a physical Hamiltonian eigenvalue. Those are distinct
objects. No score or actual near-threshold norm lower is claimed.
