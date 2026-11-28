# Complete physical thermal-state response to the Wilson mass

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, mass agent /root/mass.
Task stage41-physical-20261125,
[Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107),
under Issue 104; canonical input
2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb.

For the actual unfluxed Wilson–Majorana transfer on $N^4$ sites, with
antiperiodic temporal spin and every real $m>-1$, this note proves

\[
\left\|\partial_m\rho_m\right\|_1
\le\frac{3N^4}{1+m},\qquad
\rho_m=\frac{T_m^N}{\operatorname{Tr}_{\rm phys}(T_m^N)}.
\tag{1}
\]

The trace norm is the sum of singular values on the full physical
Hilbert space. The bound is independent of the gauge coupling and
has an explicit volume cost. It concerns the complete state and fixed
bounded physical tests. It does not turn the original clover
supercurrent into a uniformly bounded test or prove a relative Ward
determinant estimate.

## 1. The fixed physical space and exact local mass order

Use the original canonical coherent convention in
[signed_mass_transfer_boundary.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md),
and the full mass domain proved in
[wilson_mass_normalization.md](../../stage45_curved_20261124/mass/wilson_mass_normalization.md).
The spatial one-particle matrix and full Fock density are exactly

\[
\begin{aligned}
B_m&=(1+m)I+W_s,\qquad 0\le W_s\le6I,\\
F_m^{\rm can}
&=e^{-c^TA_{\rm can}c/2}
  \det B_m\,\Gamma(B_m^{-1})
  e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\end{aligned}
\tag{2}
\]

There are $6N^3$ canonical complex modes on a slice.
$A_{\rm can}$ is independent of $m$. All occupation degrees of the
original complete exterior operator $\Gamma$ are retained.

On an occupation vector for $B_m$, the middle factor of (2) is the
product of the eigenvalues of $B_m$ on its unoccupied modes. Its
logarithmic derivative is the sum of their reciprocals. Every such
reciprocal is at most $(1+m)^{-1}$. Simultaneous diagonalization for
this calculation therefore gives the full operator inequality

\[
0\le\partial_m F_m^{\rm can}
\le\frac{6N^3}{1+m}F_m^{\rm can}.
\tag{3}
\]

The exterior pairing factors in (2) are fixed in mass, so their
congruence preserves (3), including every completely occupied state.
The middle factor itself is a matrix polynomial in $m$: it consists
of the complementary minors of $B_m$. No inverse singularity is
introduced in the complete expression.

Choose the kinetic-centered transfer on the same physical Hilbert
space at every mass,

\[
T_m=K^{1/2}vF_m^{\rm can}K^{1/2}.
\tag{4}
\]

$K$ is the unchanged positive gauge convolution and $v$ the unchanged
spatial Wilson weight. The gauge-invariant physical Hilbert space
and its inner product do not depend on $m$. Both congruence factors
in (4) are mass independent, so

\[
0\le\partial_mT_m\le\frac{6N^3}{1+m}T_m.
\tag{5}
\]

This is the actual canonical normalization, including the original
Berezin change of variables. A common positive scalar factor in the
partition cancels in $\rho_m$; no source-specific normalization is
discarded.

At finite $N$ and positive coupling, $K^{1/2}$ is Hilbert–Schmidt,
the slice multiplication is bounded and strictly positive, and $T_m$
is injective and trace class. Its dependence on $m$ is a finite
operator polynomial with trace-class coefficients. Thus powers,
traces and trace-norm derivatives used below exist. Equation (5)
defines a unique bounded self-adjoint extension of the relative
quadratic form

\[
0\le T_m^{-1/2}(\partial_mT_m)T_m^{-1/2}
\le\frac{6N^3}{1+m}I.
\tag{6}
\]

The inverse half powers in (6) define the form on their dense domain;
only its bounded extension is used. No finite-dimensional physical
replacement is made.

## 2. Exact normalized derivative with its entire subtraction

Differentiate the complete $N$-fold product, preserving order:

\[
\begin{aligned}
\partial_m(T_m^N)
&=\sum_{j=0}^{N-1}T_m^j(\partial_mT_m)T_m^{N-1-j},\\
\partial_m\log Z_N(m)
&=N\operatorname{Tr}_{\rm phys}\left[
 \rho_m T_m^{-1/2}(\partial_mT_m)T_m^{-1/2}\right].
\end{aligned}
\tag{7}
\]

The second line follows by cyclicity of each complete trace, not by
commuting the mass derivative with $T_m$. Subtracting the derivative
of the physical normalizer gives the exact identity

\[
\begin{aligned}
\partial_m\rho_m
={}&\sum_{j=0}^{N-1}
\rho_m^{(j+1/2)/N}\\
&\quad\times\left[
T_m^{-1/2}(\partial_mT_m)T_m^{-1/2}
-\frac{\partial_m\log Z_N(m)}{N}I
\right]\rho_m^{1-(j+1/2)/N}.
\end{aligned}
\tag{8}
\]

Every original time slice contributes. The subtraction in (8) is
the full connected-normalization subtraction. The terms at $j$ and
$N-1-j$ are adjoints, as required for the derivative of a state.

## 3. The factor one half in the trace-norm bound

For any bounded self-adjoint operator $B$ and $0\le s\le1/2$,
Hilbert–Schmidt Cauchy–Schwarz gives

\[
\begin{aligned}
\|\rho_m^sB\rho_m^{1-s}\|_1
&\le
\|\rho_m^sB\rho_m^{1/2-s}\|_2\,
\|\rho_m^{1/2}\|_2\\
&=\left[
\operatorname{Tr}_{\rm phys}
(\rho_m^{1-2s}B\rho_m^{2s}B)
\right]^{1/2}\\
&\le\left[\operatorname{Tr}_{\rm phys}(\rho_mB^2)\right]^{1/2}.
\end{aligned}
\tag{9}
\]

For the last inequality, expand in the complete eigenbasis of
$\rho_m$ and use the weighted arithmetic–geometric inequality on
the two eigenvalues in each matrix element. The sums with the two
weights agree because $B$ is self-adjoint. All resulting terms are
nonnegative and are bounded by the finite trace on the last line.
This justifies the full infinite sum without cutting the physical
space. Taking adjoints proves (9) also for $1/2\le s\le1$.

Apply (9) to the centered operator in brackets in (8). By (6),
its squared thermal expectation is the variance of an operator
whose spectrum lies in $[0,6N^3/(1+m)]$. Explicitly,

\[
\begin{aligned}
&\operatorname{Tr}_{\rm phys}
\left\{\rho_m\left[
T_m^{-1/2}(\partial_mT_m)T_m^{-1/2}
-\frac{\partial_m\log Z_N(m)}{N}I
\right]^2\right\}\\
&\quad=
\operatorname{Tr}_{\rm phys}
\left\{\rho_m\left[
T_m^{-1/2}(\partial_mT_m)T_m^{-1/2}
-\frac{3N^3}{1+m}I
\right]^2\right\}
-\left[
\frac{\partial_m\log Z_N(m)}{N}
-\frac{3N^3}{1+m}
\right]^2\\
&\quad\le\frac{9N^6}{(1+m)^2}.
\end{aligned}
\tag{10}
\]

The subtracted scalar square is retained. The last inequality uses
the squared spectral distance from the midpoint of the interval
in (6). Each of the $N$ terms in (8) therefore has trace norm at
most $3N^3/(1+m)$. Their sum proves (1).

For $-1<m<m'$ integration in trace norm gives the explicit finite
comparison

\[
\boxed{\ 
\|\rho_{m'}-\rho_m\|_1
\le\min\left\{2,\,
3N^4\log\frac{1+m'}{1+m}\right\}.
\ }
\tag{11}
\]

The number two is the exact general distance bound for two normalized
positive states. Neither estimate assumes a gap between transfer
eigenvalues or a simple largest eigenvalue.

## 4. What this controls, and the actual Ward source boundary

For every fixed bounded operator $B$ on the physical Hilbert space,
trace duality gives

\[
\left|\partial_m\operatorname{Tr}_{\rm phys}(\rho_mB)\right|
\le\frac{3N^4}{1+m}\|B\|.
\tag{12}
\]

For a differentiable mass-dependent bounded insertion the complete
statement is instead

\[
\begin{aligned}
\partial_m\operatorname{Tr}_{\rm phys}(\rho_mB_m)
&=\operatorname{Tr}_{\rm phys}((\partial_m\rho_m)B_m)
 +\operatorname{Tr}_{\rm phys}(\rho_m\partial_mB_m),\\
\left|\partial_m\operatorname{Tr}_{\rm phys}(\rho_mB_m)\right|
&\le\frac{3N^4}{1+m}\|B_m\|+\|\partial_mB_m\|.
\end{aligned}
\tag{13}
\]

The second term in the first line is not optional.
For the original Ward sources, expressing temporal clovers in
the transfer introduces angular generators, full coherent density
factors and distinct time placements. The resulting separated
insertion is not an established uniformly bounded, mass-independent
$B$. Its mass derivative also differentiates each intervening
transfer and the complete marked kernels. Equation (13) is not
a license to omit those terms or their contacts.

This bound is an actual-model replacement for an exponential
vacuum comparison when the observable is a bounded physical test.
It does not give a cutoff-uniform error on a mass window of width
$g_N^2=K_0/\log N$: its displayed volume factor remains $N^4$.
It also supplies no lower bound for the mixed determinant in
[physical_ward_reflection_and_spectrum.md](physical_ward_reflection_and_spectrum.md).
The interacting shifted mass and admission of its original sources
remain unproved. No milestone credit is claimed.
