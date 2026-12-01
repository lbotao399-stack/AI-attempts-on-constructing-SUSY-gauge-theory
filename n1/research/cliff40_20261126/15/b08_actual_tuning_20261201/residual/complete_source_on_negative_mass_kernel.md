# The complete clover source on an exact negative-mass Dirac kernel

1 December 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/signed_estimate`. Research input:
`9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.

**A background diagnostic, not a physical endpoint or residual theorem.**
The constant-link Dirac kernel was also found independently by
`/root/endpoint_structure` in this research cycle. The additional
calculation here evaluates all four leaves of every original clover and
all four spinor outputs of the actual linear sources on that kernel.
Both complete electric and magnetic sources annihilate every exhibited
kernel vector. Consequently
this family refutes a configurationwise Dirac gap on the negative mass
cap, but does not refute an estimate sewn to the complete physical source.

## 1. Original links, spin structure, and full Wilson matrix

Keep every admitted cutoff and the original negative part of the cap:

\[
3\mid N,\qquad N\ge36,\qquad -1/2592\le m<0.
\tag{1}
\]

Use the original anti-Hermitian generators
\(T_j=-i\sigma_j/2\), the full four-dimensional Euclidean Clifford
matrices, and the [original clover and Wilson definitions][current].
At every lattice site set the links to

\[
\begin{aligned}
U_0&=\cos\!\left(\frac{\pi}{2N}\right)I_2
       +2\sin\!\left(\frac{\pi}{2N}\right)T_3,\\
U_1&=\sqrt{1+m/2}\,I_2+\sqrt{-2m}\,T_1,\\
U_2&=\sqrt{1+m/2}\,I_2+\sqrt{-2m}\,T_2,\\
U_3&=I_2.
\end{aligned}
\tag{2}
\]

Their determinants and squared norms equal one exactly. The adjoint
spatial rotation has cosine \(1+m\) and positive sine
\(\sqrt{-2m-m^2}\); the temporal adjoint rotation angle is \(\pi/N\).
These are allowed original compact links, with their original positive
Wilson weight at every finite positive coupling.

For a nonzero full spinor \(u_a\) satisfying
\((i\gamma_1-\gamma_2)u=0\), consider the complexified adjoint test field

\[
\lambda_a(x)=e^{i\pi x_0/N}(T_1+iT_2)u_a.
\tag{3}
\]

The matrix \(i\gamma_1-\gamma_2\) has rank two on the full four-spinor
space, so such test fields exist. This selects a vector on which to
evaluate the original full matrix; it makes no restriction on the
integrated fermion field, any physical transfer space, or any source
readout. The full spinor index \(a\) remains open.

The temporal phase obeys the original antiperiodic boundary condition.
Moreover,

\[
\operatorname{Ad}(U_0)(T_1+iT_2)
=e^{-i\pi/N}(T_1+iT_2).
\tag{4}
\]

Thus both temporal shifts act as the identity on (3), including at the
antiperiodic seam. With the original Wilson and skew terms from the
current source, direct full color transport gives

\[
\begin{aligned}
\sum_{\mu=0}^{3}
\left[I-\frac{T_\mu+T_\mu^\dagger}{2}\right]\lambda
&=-m\lambda,\\
\frac12\sum_{\mu=0}^{3}
\gamma_\mu(T_\mu-T_\mu^\dagger)\lambda
&=e^{i\pi x_0/N}\sqrt{-2m-m^2}\,
T_3(i\gamma_1-\gamma_2)u=0.
\end{aligned}
\tag{5}
\]

Here \(T_\mu\) denotes the original lattice shift; \(T_j\) carrying a
color label in (2)--(4) denotes the original Lie algebra generator, as in
the input source. Equation (5) therefore proves

\[
\boxed{D_W(m)\lambda=0.}
\tag{6}
\]

The other temporal phase is also retained: replace the field in (3) by
\(e^{-i\pi x_0/N}(T_1-iT_2)u_a\), with
\((-i\gamma_1-\gamma_2)u=0\). The same complete calculation gives (6).
Each phase has two linearly independent full spinor vectors. In
particular, the original Dirac matrix is singular throughout this
background family. No statement about the signed gauge integral follows
from the presence of these background kernels.

## 2. All original clover leaves and source outputs

For every plane use exactly the original four paths

\[
(+\mu,+\nu,-\mu,-\nu),\quad
(+\nu,-\mu,-\nu,+\mu),\quad
(-\mu,-\nu,+\mu,+\nu),\quad
(-\nu,+\mu,+\nu,-\mu),
\tag{7}
\]

and their complete anti-Hermitian differences with coefficient \(1/8\).
Multiplying the four ordered products in each of the six planes gives

\[
\begin{aligned}
F_{01}&=\sin(\pi/N)\sqrt{-2m-m^2}\,T_2,\\
F_{02}&=-\sin(\pi/N)\sqrt{-2m-m^2}\,T_1,\\
F_{12}&=(-2m-m^2)T_3,\\
F_{03}&=F_{13}=F_{23}=0.
\end{aligned}
\tag{8}
\]

The last three planes are zero after their four products are evaluated;
they are not removed from the clover definition. The first three include
the terms from every leaf. In particular \(F_{12}\ne0\) for (1), so
the original curvature does not vanish on these backgrounds.

Apply the complete original source rows to (3). Color contraction and
the exact Clifford products in (8) give

\[
\begin{aligned}
\chi^E_a(x)
&=e^{i\pi x_0/N}\sin(\pi/N)\sqrt{-2m-m^2}\,
   [\gamma_0(i\gamma_1-\gamma_2)u]_a=0,\\
\chi^B_a(x)&=0,\\
\chi_a(x)&=\chi^E_a(x)+\chi^B_a(x)=0,\\
(T_0)_a(x)&=(\gamma_0\chi^E)_a(x)=0,\\
(S_0)_a(x)&=[\gamma_0(\chi^E+\chi^B)-2T_0]_a(x)=0.
\end{aligned}
\tag{9}
\]

Every equality in (9) holds for all four original output positions.
For the other phase the electric expression contains
\(\gamma_0(-i\gamma_1-\gamma_2)u\), and the same five rows vanish.
The magnetic vanishing is the exact full color contraction between
the curvature in the third color direction and the test field in the
first two directions. No spinor trace, color trace, or source term has
been discarded.

## 3. What the diagnostic establishes

Equations (2)--(6) rule out a uniform configurationwise estimate of the
full inverse Dirac matrix on the negative mass cap. Equations (8)--(9)
simultaneously show why this particular kernel family cannot establish
failure of an estimate relative to the complete original current: the
tested kernel vectors are annihilated by its source rows.

This is an exact evaluation at allowed backgrounds. The original Haar
integral is not replaced by this family. No claim is made that all
Dirac-kernel vectors at these backgrounds are annihilated, that source
division through a singular matrix is defined, or that the associated
physical numerator, determinant, or electric readouts have any particular
sign or value. The full force, Wilson remainder, cubic Ward contacts,
signed Pfaffian minors, both thermal arcs, and both independent physical
source histories remain in the original problem. Their integrated
control is still required. This note supplies no completion credit.

The adjacent exact checker verifies the full twelve-dimensional
spinor/color Wilson action on both sets of test vectors, all six clover
planes with their four ordered leaves, and every output of the five
source rows in (9). Its trigonometric identities and Clifford identities
are exact; it does not run a numerical gauge integral or replace any
admitted lattice by a small lattice fixture.

[current]: ../../b08_bv_exact_center_20261129/haar/inputs/current_and_ward.md
