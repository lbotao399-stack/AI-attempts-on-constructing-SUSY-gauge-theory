# X2b: a short-cut electric estimate with the derivative-on-cutoff term

Work on the actual signed Wilson–Majorana physical transfer in the
kinetic-centered electric frame \(L=K^{1/2}AK^{1/2}\) with
\(\rho=L^N/\operatorname{Tr}L^N\). This is the true signed thermal
normalizer via the transfer correspondence; no Pfaffian absolute
value has been taken. The calculation below treats the
generator-supported electric branch of a complete coherent mark.
Other canonical contact pieces of the full word remain independent.

## Exact physical cutoff for electric representations

For a fixed spatial bond and root endpoint let \(J_a=-iX_a\),
\(C_e=\sum_a J_a^2\), and \(H^a\) be the actual coherent
annihilator or creator with its color and fixed spin coefficient.
The singlet contraction \(B_e=\sum_a J_a H^a\) preserves the
physical Hilbert space and commutes with the active link Casimir;
\(B_e^\dagger B_e,B_eB_e^\dagger\preceq 3\|f\|^2C_e\) by the
actual local CAR norm. Both electric halves retain their native
generator signs and coefficients before taking absolute norms.
The curvature normalized by \(g\) gives a fixed coefficient
times \(\beta^{-1/2}B_e\) for each such branch.

For \(P_M=\mathbf1_{C_e>M\beta}\), at a cut with **no** thermal collar
the exact complete-generator error satisfies
\[
 \|P_M\beta^{-1/2}B_e\rho^{1/2}\|_2^2
   \le 3\|f\|^2\,\omega((C_e/\beta)\mathbf1_{C_e>M\beta}).
\]
The same holds for the other orientation. It follows on the
actual vanishing-mass logarithmic family of #53 that the right side
tends to zero as \(N\to\infty\) and then \(M\to\infty\), by its
positive electric Casimir uniform integrability theorem. To state
this relative to a nonzero **original** source normalization
\(S=\|V\rho^{1/2}\|_2^2\) divide the displayed bound by \(S\);
a lower bound for \(S\) is a separate requirement. This cutoff is
a physical local representation event at one electric slice,
not a configuration-space plaquette deletion. For several
generator marks its extension would need joint higher rooted
moments, not just the proved second moment.

## Noncommuting smooth coordinate cutoff and a fixed-collar criterion

Let \(b\) be real gauge-invariant multiplication by a smooth
bounded scalar in the **same** electric coordinate frame, \(0\le
b\le1\). The literal cut derivative is
\[
 [J_a,b]=-i(X_a b),\qquad
 [B_e,b]= -i\sum_a(X_a b)H^a .
\]
It is not discarded. A useful estimate at the natural electric
scale uses soft local kinetic clipping
\(J_a^{(M)}=J_a e^{-C_e/(M\beta)}\). Here \(C_e\) commutes with
\(J_a\) because it is the bi-invariant link Casimir. At arbitrary
\(t>0\) one has the exact operator bound
\[
 \|[J_a e^{-tC_e},b]\|
 \le C\big(\|\nabla_e b\|_\infty+
                    \sqrt t\|\Delta_e b\|_\infty\big).                 \tag{1}
\]
Proof: split the direct commutator \([J_a,b]e^{-tC_e}\). For
the other part use
\([e^{-t C_e},b]=-\int_0^t e^{-(t-s)C_e}[C_e,b]e^{-s C_e}ds\).
In this integral the two terms of
\([C_e,b]=-2\sum_c (X_c b)X_c-(\Delta_e b)\)
are bounded using \(\|X_c e^{-s C_e}\|\le C s^{-1/2}\)
and \(\|J_a e^{-(t-s)C_e}\|\le C(t-s)^{-1/2}\).
The first integral has weight \(s^{-1/2}(t-s)^{-1/2}\), with
constant integral; the second is \(O(\sqrt t)\).
This can first be proved on smooth finite matrix coefficients and
extended by the bounded estimates. The singlet contraction with
the Fock row remains on the physical subspace. There is no
assumption that the smoothed coordinate cutoff commutes with \(L\).

Write \(t=(M\beta)^{-1}\) and split into the true high spectral
remainder plus \(J_a^{(M)}\). Triangle inequality, (1), and
\(\|J_a^{(M)}\|\le C\sqrt{M\beta}\) give the source-relative
criterion
\[
 \boxed{\displaystyle
 \frac{\|b\,\beta^{-1/2} B_e\rho^{1/2}\|_2}{\sqrt S}
 \le \frac{C\|f\|}{\sqrt S}
 \left[
 \omega\!\left(\frac{C_e}{\beta}
        (1-e^{-C_e/(M\beta)})^2\right)^{1/2}
 +\sqrt{M\,\omega(b^2)}
 +\frac{\|\nabla_e b\|_\infty}{\sqrt\beta}
 +\frac{\|\Delta_e b\|_\infty}{\beta\sqrt M}
 \right].
 }\tag{2}
\]
The first term tends to zero in iterated \(N\to\infty,M\to\infty\)
by the actual #53 uniform integrability, not by an unproved fourth
Casimir moment. Deriving (2) does not spend a thermal separation
factor \(a/N\). A finite number of generator branches can be
summed; commuting the cutoff through a product of generators uses
the full Leibniz sum of derivative-on-cutoff terms and requires
additional moments for the remaining marks.

For a smooth bad-event onset in a fixed spatial plaquette defect
\(d=1-\tfrac12\operatorname{tr}U_P\), take \(b=\varphi(d/\delta)\)
with \(\varphi=0\) below \(1/2\), \(\varphi=1\) above \(1\), and
bounded derivatives. The exact \(SU(2)\) quaternion differential
gives \(|X d|\le C\sqrt d\), \(|X^2 d|\le C\) for an incident
link, so (2)'s two derivative costs are
\(O((\beta\delta)^{-1/2})\) and
\(O((\beta\delta)^{-1}M^{-1/2})\). The same holds for a fixed
product of cutoffs with a fixed number of incident plaquettes.
This is the explicit contact cost of moving the smoothed cut.
For \(\beta\delta\to\infty\), if \(\omega(b^2)\to0\) and the
actual \(S\) stays bounded below, first take the lattice limit
at fixed \(M\), then \(M\to\infty\); the rooted electric cut error
vanishes on a single slice.

## Exact plaquette-mean bridge into the native electric frame

Here the needed scalar \(\omega_L(b^2)\) follows from the original
spatial pressure; one must compare the means, not identify the
cutoff operators. For \(q=\tfrac12\operatorname{tr}_{\bf2}U_P\) of one
spatial face, \(q\) is real multiplication and commutes with the
complete \(A=vF\), including all its Fock occupations. Define
\(M=K^{-1/2}q K^{1/2}\) on the finite-label core for the four face links.
Cyclicity in the original spatial trace \(T=A^{1/2}KA^{1/2}\) and its
exact polar companion \(L\) gives
\[
 Z\,\omega_T(q)
 =\operatorname{Tr}\!\left(L^{N-1}K^{1/2}AqK^{1/2}\right),
 \qquad K^{1/2}AqK^{1/2}=L M.
 \tag{3}
\]
Only the face labels matter in \(M\), since the untouched central
electric convolutions commute with \(q\).

Let \(d_e=2j_e+1\) be the four physical link dimensions, and
let \(q_{\sigma}\) be its matrix band taking \(d\) to \(d+\sigma\),
where each \(\sigma_e=\pm1\). There are at most 16 bands because
multiplication by a matrix in the fundamental representation on
each of the four distinct links changes its spin by \(\pm1/2\).
Orientation/inversion on a link does not change this selection
rule (the \(SU(2)\) fundamental is self-dual). The decomposition
is exact in the physical Gauss subspace, since \(q\) and every
product of link-label projections commute with Gauss. For each
fixed \(\sigma\) the projected input and output label blocks
are orthogonal; the block norm is at most \(\|q\|\le1\).

Write \(\lambda_d=2e^{-\beta}I_d(\beta)/\beta\) for the exact
positive Wilson link convolution eigenvalues. The adjacent
ratios satisfy
\[
 \frac1{1+2(d+1)/\beta}\le
           \frac{\lambda_{d+1}}{\lambda_d}\le1 .
\]
Indeed \(I_{d+1}/I_d<1\) for positive argument follows from
the Riccati equation \(r'=1-(2d+1)r/\beta-r^2\), with
\(r\to0\) at zero. The recurrence
\(I_d-I_{d+2}=2(d+1)I_{d+1}/\beta\) then gives the lower bound.
On a band let \(r=\prod_e\lambda_{d_e+\sigma_e}/\lambda_{d_e}\).
The \(M\)-factor is \(r^{-1/2}\), and its adjoint's factor on
that same band is \(r^{1/2}\). By (3) the diagonal thermal
expectation of \(M\) is real, so symmetrize before estimating.
Set \(x=2(\max_e d_e+2)/\beta\).
Then \(u=\max(r^{1/2},r^{-1/2})\le(1+x)^2\), and exactly
\[
 0\le\tfrac12(u+u^{-1})-1
   =\frac{(u-1)^2}{2u}
   \le\frac{x^2(2+x)^2}{2(1+x)^2}\le2x^2.
\]
This square is critical: on large labels there are only second
moments available, not fourth mixed moments. Cauchy–Schwarz for
each finite shift uses
\(2\|v_d\|\|v_{d+\sigma}\|\le\|v_d\|^2+\|v_{d+\sigma}\|^2\);
the output weights are also bounded by
\(C\beta^{-2}(1+\sum_e d_e^2)\), since shifts are at most one.
It follows as a literal quadratic-form estimate on the projected
physical space that
\[
 |\langle v,((M+M^\dagger)/2-q)v\rangle|
   \le C\beta^{-2}\langle v,(1+\sum_e d_e^2)v\rangle.
 \tag{4}
\]
The unsymmetrized \(M\) has a finite-label form bound with weight
\(C(1+eta^{-2}\sum_e d_e^2)\), since its coefficient is at most
\((1+x)^2\).

For trace justification take an eigenvector of positive \(L\).
The #53 second moment puts it in the weighted form domain of
\(\sum d_e^2\), and truncation in those four labels converges
in the corresponding form norm. On each truncation (3) is a
bounded product identity, because \(K^{1/2}M=qK^{1/2}\).
Pair the right truncated vector with the untruncated eigenvector
on the left in (3), pass by the finite-shift form bound, and
then sum with the actual \(L^N\) weights. Thus no inverse of
\(K\) is taken on a general high-representation vector.
The exact electric second moment from #53 and (4) now give
\[
 |\omega_T(q)-\omega_L(q)|\le C/\beta .
\]
Therefore the **coordinate** \(b=\varphi((1-q)/\delta)\) in the
kinetic frame obeys
\(\omega_L(b^2)\le2\omega_L(1-q)/\delta=O((\beta\delta)^{-1})\),
using the actual spatial pressure for \(\omega_T(1-q)\).
Substitution into (2) proves a true zero-collar electric-generator
cutoff estimate in the original physical thermal trace, on the
proved vanishing-mass window. It applies to a fixed number of
local single-generator branches; a fixed-support union of cutoffs
follows by a sum of smooth cutoff multipliers. For fixed \(M\) the
explicit commutator and cutoff terms vanish when \(\beta\delta\to
\infty\); then send \(M\to\infty\) in the generator tail. The
uncut physical norm \(S\) still needs its own positive lower
bound. The estimates are not rates uniform in \(M\).

The mapped operator of the original spatial-slice cutoff remains
\(WbW^\dagger\), not \(b\); the comparison here transfers the
*spatial plaquette mean* and supplies a legitimate electric-frame
coordinate cutoff, without proving operator equality for arbitrary
words. Products of generator marks, necessarily including all
derivative-on-cutoff contacts, can require higher mixed rooted
moments. No global polymer summability or score change follows.
