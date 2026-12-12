# R182: weighted time variation of the actual signed fixed-read H³ remainder

D06 / Issue #300, evidence PR #303, Wilson–Majorana, human operator
Renko6626, native ChatGPT Astra. Parent
b114db28ad688ff252a0eaf2b310e389b8ea0dd3, observed main
7cd04130c4fd087b984ac7ce257df1064d7c31ed, frozen D06
496b64b7c802cf87e13431a8b22630ea45a352a2. Do not replace the AP/P
signed gauge–Berezin measure by a positive gauge law. The transfer spectral
squares below are those of the **same physical signed functional**.

**Result.** For the R181 actual, contact-subtracted first Wilson moment, fix
a bounded read roster with a 2+1 partition of the emitter and two reader
slots into two co-moving bounded-width intervals. Let each individual fixed
word shape and the offsets internal to each interval be held as its group
moves (arbitrary spatial placement), and let \(\tau\) move the second group
modulo \(N\). For every fixed integer \(j\ge1\), write \(d_\tau\) for the
shorter positive time separation of the group anchors measured cyclically
(with zero at coincidence), and \(E_N\) for the *actual normalized signed
statistic minus the finite-torus Gaussian coefficient* in (5) below. Then
\[
 \sup_{m,\ {\rm fixed\ roster\ placements}}
 \sum_{\tau\in\mathbb Z/N\mathbb Z}(1+d_\tau)^{j-1}
             |\Delta_\tau^j E_N(\tau)|\ \longrightarrow\ 0 .       \tag{1}
\]
Same #528 regime: \(N\ge36\), \(4\le\beta\le B_0\log N\) with
\(\beta\to\infty\), \(m\in J\Subset(-1,\infty)\); constants can depend
on the fixed roster bounds, \(J,B_0,j\). At \(j=1\) this is genuine
unnormalized time-\(\ell^1\) convergence of the first difference,
including all wrap and coincidence positions. The supremum is over fixed
internal placements, including variable but uniformly bounded coefficients
of a rigidly translated group, **not** place-dependent changes of the
roster as \(\tau\) varies. This is an improvement over summing the
pointwise little-o(\(d^{-1}\)) bound. It is not summation in space, not a
claim for \(j=0\), and not a tuned or all-AP result.

## 1. Integrated transfer estimate, including the first-difference endpoint

Use the exact [#528 two-interval proof][two], §§2–3, equations (3)–(4).
For an allowed pair of even point-polynomial groups \(A,B\), subtract true
means inside each transfer insertion, pad to equal width \(s\), and write
\(a+b=L=N-2s\). With \(T>0\) the physical transfer, the ordered covariance is
\[
 G(a)=Z^{-1}\operatorname{Tr}(T^{L-a}A_cT^aB_c)
     =Z^{-1}\sum_{i,k} w_{ik}(a)(A_c)_{ik}(B_c)_{ki},\quad
 w_{ik}(a)=\lambda_i^{L-a}\lambda_k^a .                             \tag{2}
\]
Single-group physics is translation invariant; insertion centering does not
change with \(a\). Define \(F_U(a)=Z^{-1}\sum w_{ik}(a)|(U_c)_{ik}|^2\),
exactly as in #528, with the same admissible reflected adjoints. The
original temporal AP seam can be placed in unused time for the stencil.
The present intervals have even total Grassmann parity; periodic
translation across the chosen origin induces no exterior minus sign.
Every ordering internal to each interval is retained. If the geometric
increasing translation decreases \(a\), reverse its direction and shift the
base by \(j\). This changes the distance weight by a bounded factor only.

Let \(R\ge2j+4\), \(r=\lfloor R/2\rfloor\) and
\(a\in [R,L-R-j]\). Set \(D(a)=1+\min(a,L-a)\). For each spectral pair
with \(x=\log(\lambda_k/\lambda_i)\le 0\), put \(q=e^x\le1\),
\(n=a-r\). The absolute \(j\)-th difference of its weight is
\(w(r)q^n(1-q)^j\). For \(x\ge0\) put \(q=e^{-x}\le1\) and
\(n=L-r-a-j\); the absolute difference is \(w(L-r)q^n(1-q)^j\).
These are exact identities; the index shift by \(j\) on the second
endpoint is required. The \(x=0\) contribution vanishes before summing.
In the first case \(D(a)\le 1+a\le 2(1+n)\); in the second
\(D(a)\le 1+L-a\le 2(1+n)+j\). Thus the weighted sum over \(a\) of the
absolute difference for one pair is bounded by \(C_j w(r)\) or
\(C_j w(L-r)\). Indeed for \(0\le q<1\),
\[
 (1-q)^j\sum_{n\ge0}\binom{n+j-1}{j-1}q^n=1;                       \tag{3}
\]
this is the product of \(j\) convergent geometric series, and the
binomial coefficient dominates \((1+n)^{j-1}/(j-1)!\).
Taking absolute values only of spectral terms and applying
Cauchy–Schwarz at the respective endpoints gives
\[
 \sum_{a=R}^{L-R-j} D(a)^{j-1}|\Delta^j G(a)|
 \le C_j\!\!\sum_{u\in\{r,L-r\}}\sqrt{F_A(u)F_{B^\dagger}(u)}.       \tag{4}
\]
The absolute majorant is finite since the reflected squares are finite.
For \(j=1\) one can instead sum the monotonically varying weights
exactly: \(\sum_{a=R}^{L-R-1}|\Delta w(a)|=|w(L-R)-w(R)|\).
This is why a logarithm does not appear. Crucially (4) is stronger than
the consequence of a bound on each \(\Delta^j G(a)\) separately.

In this use, raw anchor distance \(d_\tau\) and both vacant gap lengths
differ from their padded counterparts only by bounded shifts. Thus (4)
applies to the tail \(d_\tau\ge R+O(1)\); constants and endpoints can be
altered by a bounded change of \(R\). By #528 (4), the right hand side
tends to zero in \(\lim_{R\to\infty}\limsup_{\beta\to\infty}\)
uniformly in the allowed mass and spatial placements. There is no rate
in a simultaneous limit \(R=R(\beta)\) asserted by its proof.
The finitely many stencils within a fixed distance of overlap, including
ones that wrap, use the one-interval theorem after moving the seam,
with actual coincident operator ordering. The number of these stencils
is bounded in \(\beta,N\) for each fixed \(R\).

## 2. Matching the actual first moment and the Gaussian tail

Take the exact original \(H^3\) moment \(O_e=\operatorname{Tr}(H^3Y_eH)\),
the same R181 \(Y_e\), gauge \(T_e\) and Berezin \(\mathcal J_e\), and fixed
real closed-adjoint-word scalar readers \(F_i\). Let \(S_i=\beta(F_i-F_i^{\rm flat})\),
\(D_\beta=\beta\,\operatorname{div}_{\rm Haar}Y_e\),
\(J_\beta=\beta\mathcal J_e\), and \(T_\beta=\beta^{5/2}T_e\).
All are the exact finite polynomials in rooted links,
\(\sqrt\beta(U_f-I)\), and canonical gluinos supplied by
[R181, §§2–4][r181]; no change of measure or Pfaffian division is made.
Their coefficients are bounded since every term has the indicated minimum
chord count; no degree grows with the scale. Retain the two distinct true
contacts
\(C_e=\operatorname{Cov}_P(Y_eF_1,F_2)+\operatorname{Cov}_P(F_1,Y_eF_2)\).
The statistic before subtracting its Wick coefficient is exactly
\[
 X_N=\beta^4[\kappa_P(O_e,F_1,F_2)-(8/\beta)C_e]
    =8\kappa_P(D_\beta,S_1,S_2)+8\kappa_P(J_\beta,S_1,S_2)
       +\beta^{-1/2}\kappa_P(T_\beta,S_1,S_2),\qquad
 E_N=X_N-8\kappa_G(D_e^G,S_1^G,S_2^G).                              \tag{5}
\]
For each cumulant, name the pair in the same strip \(U,V\) and the
remaining observable \(W\). The three covariances to which (4) is applied
are *exactly*
\[
 \kappa_P(U,V,W)=\operatorname{Cov}_P(UV,W)
       -\langle U\rangle_P\operatorname{Cov}_P(V,W)
       -\langle V\rangle_P\operatorname{Cov}_P(U,W).
\]
This uses rigid co-motion and invariance of the separate means, including
if \(U,V\) are the **translated** pair. The scalar fields and every
Grassmann insertion here are even, so regrouping commuting even
polynomials does not reverse any internal annihilation or creation list.
The signed Berezin insertion is a local spatial/temporal hopping
bilinear times finite attached gauge words, within the allowed #528 class.
Single-strip means are uniformly bounded by the one-interval theorem,
and the \(\beta^{-1/2}\) factor in (5) is literal. In particular there is
no use of an absolute signed correlation bound at a growing read.

At fixed distances the free specialization of \(J_\beta\) against any
of the pure gauge readers vanishes: the propagator is the identity in
color and its ordered single adjoint color-generator trace is zero.
The Gaussian specialization of \(D_\beta,S_i\) is exactly the quadratic
one in R181, at the actual finite torus and all actual relative
placements. Uniform local convergence holds also under the finite
difference stencil. To control the Gaussian tail, use the
[R181 periodic curl Fourier symbol][gauss]. Multiplication by
\((e^{ip_0}-1)^k\) improves the dyadic amplitude on a nonzero annulus
of width \(\lambda\) from \(1\) to \(O_k(\lambda^k)\) (each
momentum derivative costs the corresponding \(\lambda^{-1}\)).
Discrete Fourier summation by parts on the grid as in R181 then gives
\(|\Delta_t^k K(x,y)|\le C_k(1+d_T(x,y))^{-4-k}\), including the
smallest annulus \(O(N^{-4-k})\) and the zero symbol at \(p=0\).
With both quadratic roots in one strip and the third in the other,
each connected Wick term is a triangle; two edges cross the time gap,
and the third is unchanged on translating the strip. Applying the
discrete product rule to the two crossing edges gives
\(C_j(1+d_\tau)^{-8-j}\) outside a fixed collar (shifts are bounded);
near the collar use the bounded kernel. Thus its weighted
\(\ell^1\) tail is \(O_j((1+R)^{-8})\). The Gaussian expression already
uses the identical finite periodic projector, not a replacement by
its infinite-volume value. Now combine this bound, (4) and the
finite-collar convergence, first sending \(\beta\to\infty\) at fixed
\(R\), then \(R\to\infty\). This proves (1).

Similarly, applying (4) to the centered cubic R181 bracket polynomial
scaled by \(\beta^{3/2}\) and the two \(S_i\) gives the same weighted
vanishing norm for the \(\beta^{7/2}\)-normalized centered-reader product
in [R181's parity result][parity]. The cubic Gaussian term is odd; the
expression equals its triple cumulant plus the true emitter mean times
the reader covariance. That mean is uniformly \(o(1)\); the covariance
is either independent of \(\tau\), or is a separated pair to which
(4) applies (plus its fixed collar). This does not improve its
coupling exponent. The first-moment claim (1) still concerns the
contact-subtracted quantity (5), not the full un-subtracted \(H^3\) term.

## Scope and missing estimate

The finite-order detector advantage is a summation by parts in
unrescaled lattice time. On the periodic group,
\(\sum_\tau \Delta^j E(\tau)\Phi(\tau)=(-1)^j\sum_\tau
E(\tau)\nabla_-^j\Phi(\tau)\); no estimate for \(E\) against an
arbitrary smooth physical detector follows merely from this identity.
In particular inversion at frequency \(q_0\ne0\) costs
\(|e^{iq_0}-1|^{-j}\), which diverges at small \(q_0\). See the separate
[exact positive-transfer counterexamples](temporal_slow_modes182.md).
No automatic arbitrary three-strip or spatial summation, no
quantitative rate in \(\beta\) or \(a\), no growing \(p(H)\) or Hodge
read, no full rational cofactor, no strict all-AP marked heat, and
no D06/D10 closure follow. Main #530 controlled specific current
sheet rosters in a *normalized* time moment, not this bracket
source, and main #532's Ward pressure and relative mass estimates
are not an angular source-spectrum bound.

[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c/n1/research/joint65_20261211/wilson_two_interval_limit_dec12.md
[r181]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b114db28ad688ff252a0eaf2b310e389b8ea0dd3/n1/research/november_d06_rotation_recovery_20261203/first_moment_signed_ibp181.md
[parity]: signed_finite_read_bracket181.md
[gauss]: summable_gaussian_roots181.md
