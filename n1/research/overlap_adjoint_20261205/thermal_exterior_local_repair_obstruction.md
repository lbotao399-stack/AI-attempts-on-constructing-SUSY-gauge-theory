# A thermal exterior that cannot be repaired by a small link mask

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`; C14.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro
`/root/overlap_audit`. The divided-difference improvement was suggested
by GPT-6 Astra Pro `/root` and checked below. Input main:
`5a620493a0e5f4989ec6ce00855f7a285c111afc`.
This note changes no milestone status. A distinct scope review is required.

Use the complete massless operator, original spin matrices and thermal
boundary condition in [measure_and_chiral.md](measure_and_chiral.md), and
the unchanged collar and Wilson gap in [gauge_weight.md](gauge_weight.md).
The source qualification under examination is exactly
[charged_fillings_vacuum_units.md](charged_fillings_vacuum_units.md),
equation (1): a supported completion with inverse norm at most `AN`,
in addition to its marked-column and energy conditions. The box application
is [massless_box_source_normalization.md](massless_box_source_normalization.md).

## 1. Statement on the original full thermal operator

Fix `A>0`. Take an even periodic gauge lattice of side `N`, with the original
antiperiodic temporal fermion seam. Let `U_0` be the flat temporal field

\[
 U_0(x,0)=\exp\!\left(\frac{i\pi\sigma_3}{2N}\right),
 \qquad U_0(x,j)=1\quad(j=1,2,3),                         \tag{1}
\]

where `sigma_3` is the fundamental Pauli matrix with eigenvalues `1,-1`.
Every fundamental plaquette is identity. Choose any set of `M` independent
stored positive-direction gauge links, each with its inverse backward hop.
Allow their values to vary arbitrarily and fix all other links to (1).
Every resulting field `V` admitted by the original collar satisfies

\[
 \boxed{
 \sigma_{\min}(D(V))
 \le \frac{8\sqrt M}{(1+1/\sqrt2)N^2}.}                    \tag{2}
\]

Here `D` is the existing half-normalized massless overlap operator and
`sigma_min` is its least singular value on the complete `12N^4` dimensional
spin/color/site space. If it is invertible and `M>0`, then

\[
 \boxed{
 \|D(V)^{-1}\|
 \ge \frac{(1+1/\sqrt2)N^2}{8\sqrt M}.}                    \tag{3}
\]

Consequently no filling of this exterior qualifies for the inverse
condition in the source comparison whenever

\[
 M<\frac{(1+1/\sqrt2)^2N^2}{64A^2}.                       \tag{4}
\]

Singular fillings fail that condition as well. The conclusion does not
depend on whether the mask is connected, how its terminal averaging paths
change, or whether a filling changes the topological index.

## 2. An extended full-spinor zero mode

The covariant shifts `T_mu` include the original temporal seam. Choose an
ordinary Hilbert-space test spinor `u_a(0)` in the complex adjoint color
eigenspace where the adjoint of (1) acts by `exp(i pi/N)`, with

\[
 \mathrm{chir}_a{}^b u_b(0)=-u_a(0),
 \qquad \|u(0)\|=N^{-2}.
\]

Such a spinor exists: the adjoint eigenvalues of the fundamental diagonal
matrix (1) are `1, exp(i pi/N), exp(-i pi/N)`, and the negative chirality
spin space has dimension two. Set

\[
 u_a(x)=e^{-i\pi x_0/N}u_a(0).                              \tag{5}
\]

Its temporal extension obeys `u(x+N e_0)=-u(x)`. The temporal link phase
cancels the phase change in (5), including the seam; the spatial shifts
act trivially. Thus, with counting measure on all `N^4` sites,

\[
 T_\mu(U_0)u=u,
 \qquad T_\mu(U_0)^\dagger u=u,
 \qquad \|u\|=1,
 \qquad \|u(x)\|=N^{-2}.                                  \tag{6}
\]

The original mass-one Wilson stencil is

\[
 H(U)=\mathrm{chir}\left[
 3-\frac12\sum_{\mu=0}^{3}
 \bigl((1-\gamma_\mu)T_\mu(U)
       +(1+\gamma_\mu)T_\mu(U)^\dagger\bigr)\right].        \tag{7}
\]

Equations (6)--(7) give `H(U_0)u=-chir u=u`. The original sign functional
calculus and half normalization therefore give

\[
 \mathrm{polarity}(H(U_0))u=u,
 \qquad D(U_0)u=
 \frac{1+\mathrm{chir}\,\mathrm{polarity}(H(U_0))}{2}u=0.
                                                                    \tag{8}
\]

This test vector is used only to bound a singular value of the complete
operator. The Majorana variable and its full source polynomial are unchanged.
No field component or source coefficient is removed.

## 3. The exact link-incidence estimate

Each changed stored link contributes to exactly two oriented Wilson
hops. Adjoint link matrices are unitary, so the norm of their difference
is at most two. Each spin factor `(1 +/- gamma_mu)/2` has norm one, and
the seam signs also have modulus one. By (6), the norm of each oriented
contribution to `[H(V)-H(U_0)]u` is therefore at most `2/N^2`.

At every site there are at most eight incident oriented hops. Applying
Cauchy--Schwarz to this finite sum at each site and then summing all sites
gives the complete estimate

\[
 \begin{aligned}
 \|[H(V)-H(U_0)]u\|^2
 &\le 8\sum_{\text{changed oriented hops}}
                  \|\text{the corresponding hop acting on }u\|^2\\
 &\le 8(2M)\frac{4}{N^4}
  =\frac{64M}{N^4}.
 \end{aligned}                                                     \tag{9}
\]

It counts all spin and color coordinates and all coincident endpoint
contributions. No separation of the changed links is assumed.

## 4. Full functional calculus without a physical inverse

Every admitted `V` has the original defining-kernel bound `H(V)^2 >= 1/2`.
For a real number `x` in its spectrum the divided difference obeys

\[
 \frac{\operatorname{sign}(x)-1}{x-1}
 =\begin{cases}
 0,&x\ge1/\sqrt2,\\[2pt]
 2/(1-x),&x\le-1/\sqrt2,
 \end{cases}
 \qquad
 \left|\frac{\operatorname{sign}(x)-1}{x-1}\right|
 \le\frac{2}{1+1/\sqrt2}.                                  \tag{10}
\]

The displayed quotient has value zero at `x=1`; it is a bounded scalar
function in the spectral calculus, not an inverse of `H(V)-1`.
Since `(H(V)-1)u=[H(V)-H(U_0)]u`, applying that function to the full
Hermitian matrix gives

\[
 \begin{aligned}
 D(V)u
 &=\frac{\mathrm{chir}}2
       [\mathrm{polarity}(H(V))-1]u\\
 &=\frac{\mathrm{chir}}2
       \frac{\mathrm{polarity}(H(V))-1}{H(V)-1}
       [H(V)-H(U_0)]u,\\
 \|D(V)u\|
 &\le\frac{1}{1+1/\sqrt2}\,
           \|[H(V)-H(U_0)]u\|\\
 &\le\frac{8\sqrt M}{(1+1/\sqrt2)N^2}.
 \end{aligned}                                                     \tag{11}
\]

Taking the infimum over unit test spinors in the definition of the least
singular value proves (2); inversion proves (3)--(4).

## 5. A nonempty open set of obstructed exteriors

The obstruction is stable when every fixed exterior link differs from
(1) in fundamental operator norm by less than `epsilon`. The variable
mask still has `M` links and its fillings are arbitrary in the original
admitted collar. Split the Wilson-stencil difference into the changed
mask and its exterior. The first term retains (9).

For the exterior term, the adjoint difference is at most `2 epsilon`.
For each direction, the two terms with spin factors
`(1-gamma_mu)/2` and `(1+gamma_mu)/2` have orthogonal spin ranges;
these matrices commute with the covariant shifts. Their sum has norm
at most `2 epsilon`. Summing the four directions therefore bounds the
complete exterior-stencil difference by `8 epsilon`. The same full
functional-calculus argument now proves

\[
 \sigma_{\min}(D(V))
 \le\frac{8\sqrt M/N^2+8\epsilon}{1+1/\sqrt2}.              \tag{12}
\]

In particular, if

\[
 M\le\frac{(1+1/\sqrt2)^2N^2}{1024A^2},
 \qquad
 0<\epsilon\le\min\!\left\{
 \frac{1+1/\sqrt2}{32AN},\frac1{960}\right\},                \tag{13}
\]

then every invertible admitted filling satisfies

\[
 \sigma_{\min}(D(V))\le\frac1{2AN},
 \qquad \|D(V)^{-1}\|\ge2AN>AN.                            \tag{14}
\]

The product of these open exterior link balls has positive Haar measure.
It admits supported completions: choose the variable links in the same
open balls about (1); every plaquette chord is then strictly less than
`4 epsilon <= 1/240`. The original bump is positive on that smaller ball,
so the convolution defining `w` has positive integrand near the identity
and `w` is positive there. These completions have strictly positive gauge
weight inside the original `1/120` fundamental collar. Thus the exclusion
is not an empty conditional-domain example.

No lower bound uniform in `N` is claimed for the physical probability of
this exterior set. Its product Haar volume can decrease with `N`.

## 6. Consequence for the source-normalization strategy

A box of side `L` has at most `4(L+1)^4` links. For fixed `A`, whenever
`4(L+1)^4 < (1+1/sqrt(2))^2 N^2/(64A^2)`, its exterior (1) has no
qualifying reference, even before imposing the marked-column or energy
conditions. In particular every sequence with `L^2/N -> 0` eventually
has this obstruction. It includes the box widths controlled by the
published conditional source theorem at `beta = 3 log(N)/pi^2`.

The original conditional comparison remains valid on its stated
qualifying exteriors. It cannot be extended to every exterior merely
by allowing arbitrary fillings of these small masks. Completing C14
still needs a normalized probability or complementary-source estimate
on the original full massless integral. This result does not disprove
a positive probability of qualifying exteriors or an integrated C14
bound, and it supplies no new construction points by itself.
