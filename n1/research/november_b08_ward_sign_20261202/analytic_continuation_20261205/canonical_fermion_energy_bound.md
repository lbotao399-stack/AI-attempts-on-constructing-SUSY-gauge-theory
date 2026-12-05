# Complete canonical-fermion lattice-energy bound

5 December 2026, Asia/Shanghai. Human operator: Li Botao. Derivation:
ChatGPT GPT-6 Astra Pro, /root/vacuum_margin. The coordinating /root
supplied the proposed Gaussian conjugation, positive-similarity argument
and logarithmic transfer estimate. Those are authorship contributions;
the root's cross-check is not a distinct review.

**Result.** At the original Wilson endpoint \(m=-1/2\), every fixed,
gauge-independent normalized canonical Majorana unitary changes the
full kinetic-centered one-step energy by at most \(\log148\), as a
bounded difference of closed quadratic forms. The constant is
independent of spatial volume and of \(\beta>0\). All canonical modes
and all gauge representations remain. This is a lattice-energy supplier,
not an estimate on the original separated magnetic-current ratio.

## 1. Inherited complete Gaussian and exact inverse conjugation

Use the original canonical notation of the
[complete source theorem][source], equations (1)--(3), (11)--(16),
and the [complete density identity][density], equation (3).
Their immutable Git blobs are respectively
75324f1cb1179284b54652d2eb2dc8f16e2087a5 and
4f815b2979b61e060ebbb6e5665692b1b1a53fe1.
The column \(c\) contains all \(6N^3\) canonical annihilation operators;
its adjoint is a row. The operator \(\Gamma\) contains every exterior
degree. At \(m=-1/2\),

\[
\begin{aligned}
B_m&=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),
&\frac12I\le B_m\le\frac{13}{2}I,\\
A_{\mathrm{can}}&=\frac{i}{2}\sum_{i=1}^3
       (\epsilon\sigma_i)(T_i-T_i^\dagger),
&A_{\mathrm{can}}^T=-A_{\mathrm{can}},\qquad
 \|A_{\mathrm{can}}\|\le3,\\
F_m^{\mathrm{can}}
 &=e^{-c^TA_{\mathrm{can}}c/2}\det B_m\,
       \Gamma(B_m^{-1})
       e^{-c^\dagger A_{\mathrm{can}}^\dagger(c^\dagger)^T/2}.
\end{aligned}                                                     \tag{1}
\]

The shifts are the full original real unitary spatial transports.
Thus the two matrix bounds in (1) follow from their unit norm;
each of the three summands in the pairing bound has norm at most one.
The complete Gaussian is positive and invertible at every spatial
gauge field. This does not require a nonzero many-time Pfaffian.

For the column of all annihilation and creation operators, direct
conjugation gives the exact ordered equality

\[
\begin{aligned}
&(F_m^{\mathrm{can}})^{-1}
 \binom{c}{(c^\dagger)^T}F_m^{\mathrm{can}}\\
&=
\begin{pmatrix}I&0\\-A_{\mathrm{can}}&I\end{pmatrix}
\begin{pmatrix}B_m^{-1}&0\\0&B_m^T\end{pmatrix}
\begin{pmatrix}I&-A_{\mathrm{can}}^\dagger\\0&I\end{pmatrix}
\binom{c}{(c^\dagger)^T}.
\end{aligned}                                                     \tag{2}
\]

The determinant scalar cancels. The number factor acts by
\(\operatorname{diag}(B_m^{-1},B_m^T)\); the transpose and the order
of the two shears are retained. For example the annihilation-pair
factor leaves \(c\) unchanged and changes the creation column to
\((c^\dagger)^T-A_{\mathrm{can}}c\) in inverse conjugation.
Each shear has norm at most \(1+\|A_{\mathrm{can}}\|\le4\), hence
the coefficient matrix in (2) has norm at most

\[
4\max\{\|B_m^{-1}\|,\|B_m^T\|\}\,4
\le4\cdot\frac{13}{2}\cdot4=104.                                \tag{3}
\]

This complete linear-conjugation estimate is already supplied by
equation (14) of the source theorem. Its new use here is the relative
density and transfer-energy conclusion below.

## 2. Relative density for a complete canonical Majorana

Let \(u\) be a fixed vector in the original complete one-particle space,
independent of the gauge links, with \(u^\dagger u=1\). Use
\(c(u)=u^\dagger c\) and the specified Majorana operator

\[
U=c(u)+c(u)^\dagger,\qquad U^\dagger=U,\qquad U^2=I.             \tag{4}
\]

Its full annihilation/creation coefficient row is
\((u^\dagger,u^T)\), of squared Euclidean norm two.
For every complete linear fermion expression the anticommutator
with its adjoint equals its squared coefficient norm times the
identity. Both ordered positive squares remain in this identity.
Equation (3) therefore gives

\[
\begin{aligned}
\|(F_m^{\mathrm{can}})^{-1}UF_m^{\mathrm{can}}\|
&\le104\sqrt2<148,\\
2\cdot104^2&=21632<21904=148^2.
\end{aligned}                                                     \tag{5}
\]

The finite matrix
\((F_m^{\mathrm{can}})^{-1}UF_m^{\mathrm{can}}U\) has norm at most
the right side of (5). Conjugating it by
\((F_m^{\mathrm{can}})^{1/2}\) gives the positive matrix

\[
(F_m^{\mathrm{can}})^{-1/2}
       UF_m^{\mathrm{can}}U(F_m^{\mathrm{can}})^{-1/2}.
\]

Similarity preserves its eigenvalues. Their positivity and the norm
bound in (5) show that this last matrix is at most \(148I\).
Congruence by \((F_m^{\mathrm{can}})^{1/2}\), followed by conjugation
with the same unitary \(U\), yields both inequalities

\[
\boxed{\quad
\frac1{148}F_m^{\mathrm{can}}
 \le UF_m^{\mathrm{can}}U
 \le148F_m^{\mathrm{can}}.
\quad}                                                           \tag{6}
\]

No bound on the full Gaussian condition number was used.
The matrices used for the pointwise similarity are finite at each
field; the resulting constant is uniform in that field and in \(N\).

## 3. The entire kinetic transfer and its energy form domain

Here \(K\) is the entire original Wilson gauge convolution and \(v\)
is its original scalar spatial weight. Use the kinetic-centered
presentation of the same transfer,

\[
T=K^{1/2}\,vF_m^{\mathrm{can}}\,K^{1/2}.                         \tag{7}
\]

The original canonical scalar satisfies
\(F_\kappa=(2\kappa)^{6N^3}F_m^{\mathrm{can}}\); its factor is canceled
by the original transfer normalization. Thus (7) makes no change to
the gauge law or thermal partition function. Changing from the
potential-centered presentation also transports each complete marked
operator; no original current is identified with (4) by that change.

Since \(U\) is gauge-independent, it commutes with the entire \(K\),
with \(K^{1/2}\), and with \(v\). Congruence of (6) therefore proves
on the full kinematic Hilbert space

\[
\boxed{\qquad
\frac1{148}T\le UTU\le148T.
\qquad}                                                         \tag{8}
\]

At every finite spatial volume and \(\beta>0\), the original Wilson
convolution is bounded, positive and injective; every representation
coefficient is strictly positive. The multiplier \(vF_m^{\mathrm{can}}\)
is boundedly invertible at that fixed volume. Consequently \(T\) is
bounded, positive and injective, although it has no asserted bounded
inverse. Its one-step energy \(-\log T\) is selfadjoint and bounded
below, and can be unbounded above.

To justify logarithms without an inverse-transfer assumption, take
\(0<\delta\le1\). Equation (8) implies

\[
\frac1{148}(T+\delta I)
 \le U(T+\delta I)U
 \le148(T+\delta I).
\]

The logarithm is operator monotone here: the resolvent integral for
the difference of two positive logarithms has integrand equal to
the difference of their inverses, in the reversed order.
Functional calculus and \(U^2=I\) give

\[
-\log(T+\delta I)-(\log148)I
\le U[-\log(T+\delta I)]U
\le-\log(T+\delta I)+(\log148)I.                                \tag{9}
\]

As \(\delta\) decreases to zero, \(-\log(T+\delta I)\) increases;
its lower bound \(-\log(\|T\|+1)I\) is independent of \(\delta\).
Monotone convergence of the corresponding positive forms proves
that \(U\) preserves the complete form domain of \(-\log T\).
Taking the limit in both inequalities in (9) gives

\[
\boxed{
-(\log148)I
\le U(-\log T)U-(-\log T)
\le(\log148)I
}                                                               \tag{10}
\]

as a bounded difference of forms on that common domain. In particular
it extends to a bounded selfadjoint operator of norm at most
\(\log148\). Any original scalar energy subtraction cancels from
the difference. Restoring temporal spacing \(a_t\), the energy
cost is at most \((\log148)/a_t\); for \(a_t=1/N\), it is
\(N\log148\). No uniform bound in physical energy units is claimed.

## 4. Original-source and gauge scope

The full-space statement permits charged intermediate states.
A fixed operator (4) generally does not preserve the Gauss-invariant
physical space, so it is not inserted into a physical Gibbs trace
using an unproved cyclicity or equilibrium identity.
The bound does not identify the largest full-space transfer eigenvalue
with the largest physical one.

The actual balanced gluino contains \(B_m^{-1/2}\) and the original
coherent orders. A physical magnetic source additionally contains its
gauge-dependent clover. Those coefficients do not commute with the
entire \(K\). Therefore (8)--(10) do not bound that complete magnetic
mark, its density derivative, or its original separated-current ratio.
All source contacts, the original thermal seam and the original
normalization remain as in the source theorem. No score or gate closure
is claimed.

## Exact verification

The accompanying check_canonical_fermion_energy_bound.py uses the
complete six-mode algebra and all 64 Fock states. It verifies every
annihilation and creation row of (2), noncommuting number/pairing
coefficients, complex normalized Majorana smears, positive relative
density forms and the full kinetic sandwich with a noncommuting
two-value gauge fixture. The fixture is exact algebra, not a gauge
quadrature. The unbounded logarithm and its form domain are justified
by (9)--(10), not by finite numerical spectral sampling.
The author replay passed 609 exact assertions, including all twelve
canonical rows, three normalized complex Majorana smears, every
positive-elimination pivot and the complete 128-dimensional kinetic
fixture. The number matrix includes both endpoint eigenvalues
one half and thirteen halves.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/74550a0e38db543b07de0ee34fc4efd85aec0222/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
