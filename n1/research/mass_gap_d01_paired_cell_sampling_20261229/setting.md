# The local second eigenvalue test

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

## 1. The question

On the actual gauge draw the positive heights can
be arbitrarily close, small and numerous. Retaining
only one signed coefficient below a physical cutoff
does not bound the variation of a comparison on
partitions **inside** that interval. Even the sign
of the residual can depend on the assignment of
different heights to different slots.
Use the [scope decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1571#issuecomment-8182905846)
and the [degree-six example](../mass_gap_d01_sharp_lines_20261229/D01-1405-exact-degree-six-first-quaternion-counterexample-600-dec29.md).
The test below is sufficient for the original comparison
on a class of histories. Its distinctive feature is
that an entire quaternion line can be trapped in one
cell. This can happen in **many** cells. A tensor
estimate demanding separation of all its complex
arguments can then lose the very coefficient to be
estimated.

## 2. Original quantities

Use [Blocks §1](../mass_gap_d01_rank_free_projected_moments_20261229/blocks.md),
[Selection §1](../mass_gap_d01_growing_rank_spatial_tests_20261229/selection.md),
[Hierarchy §1](../mass_gap_d01_growing_rank_spatial_tests_20261229/hierarchy.md) and
[Endpoint (1)](../mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md),
including the November estimates of
[the pinned manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120 used in that construction,
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
In particular take the original fitted
massless $SU(2)$ adjoint Majorana half-overlap,
periodic links, the physical Wilson weight and collar,
four antiperiodic fermion seams, positive orientation
and exponent, zero angle and trivial imposed center.
Use the selected couplings, energy and common trajectory
with the terminal plateau of the cited construction.
Here $N$ increases at fixed selected period $d$,
observation level $s$ and plateau parameters $J,L$,
prior to the common choice of onsets. Keep
$$
 a=a_N,\quad q=a/\beta_N,\quad
 u=\lceil N^\theta\rceil,\quad 0<\theta<1,\qquad
 [Y]=\mathcal Z^{-1}\int Y\,d\mu .
$$
This integrates the original linked history **before**
the vacuum Pfaffian, using its one unmarked divisor.
Write $P_N$ for a polynomial in $1+N$ and allow costs
$C_*=P_N Y_N^C$ where $Y_N\ge1$ and
$\log Y_N=o(u)$. Increase these costs a fixed number
of times when necessary.

Let $W$ be the undivided centered scalar word of
[Edges §1](../overlap_adjoint_20261205/overlap_window_edges_dec28.md).
Use the full displayed order, actual compulsory
kernel exterior, actual complementary coefficient
and both signs. A mark $I$ is either empty or one
complex coordinate row $f$ of $F=B-T$ in
[Interval (2)](../overlap_adjoint_20261205/overlap_window_interval_dec28.md),
with its multiplier already included. Call that sign
plus, exchanging the names when necessary. Every
ordinary numerical row $x^\dagger$ enters as
$\sqrt q\,x^\dagger$. Use the notation
$$
      Z=L_+\operatorname{diag}(s_i)L_-^T,\qquad
      s_i=q\sqrt{1-c_i^2}/c_i\quad(c_i>0)
$$
for the ordinary mixed form in these units, including
the unitary spin transport in its columns. This is
a transpose. The row pair gives
$x^\dagger Z\bar y$. The mark column in the minus
variables is $g=Z^T f^T/\sqrt q$ up to the fixed order
sign. No inverse is used on the kernel.
All norms are in the original counting convention.
Use the chiral antiunitary spin partner $J_{\rm sp}$.
A quaternion line has **two complex dimensions**,
with orthonormal basis $v,J_{\rm sp}v$ for a unit
column $v$, in the appropriate column convention.

## 3. A sufficient condition

Fix an integer $M\ge2$ bounding the number of
ordinary arguments. For every estimate omit the
draws where the total complex kernel dimension
exceeds $M+1$. All the words at issue then vanish.
Write
$$
  E_\pm=E_{[0,t),\pm},\quad R=\dim_{\mathbb C}E_{(0,t),+},
  \qquad G=q/t,\quad D=G/2,\quad
  \delta=1/(64M^2).
$$
Use the same letter for a projection and its range.
Take $0<t\le1/2$, $t\le Ca$, $G\le C_*$.
The number $R$ is also the positive target dimension
of the other sign. Thresholds may be measurable
on the draw. The cutoff $t$ is auxiliary.
The conclusion covers independent heights on
**the full spectrum**.

Form the quaternion space
$$
   V=E_+\oplus E_-\quad (I=\varnothing),\qquad
   V=E_+\oplus(E_-+\mathbb H g)\quad (I=f),                         \tag{1}
$$
where $\mathbb H g$ means the complex span of $g$
and its partner. Only the component outside $E_-$
can add a line. For a spatial set $A$ let
$\lambda_j(V,A)$ be the eigenvalues in decreasing
order of $\Pi_V\mathbf1_A\Pi_V$ on $V$, counted
**once per quaternion line**, padded by zero.
The set tests all colors, spins and both signs.

Choose $0<h\le\min(1/64,d/256)$ with $h^{-1}\le C_*$.
The spatial condition is
$$
    \boxed{\quad \lambda_2(V,B(z,64h))\le\delta
                        \quad\text{at every site }z .\quad}         \tag{2}
$$
Use torus distance. We also give variants in
[Variants](variants.md). In the bounded rank case one
can instead impose (2) just on the cores for every
one of the offsets of [Recovery](recovery.md).
[Several local lines](several.md) gives a further
variant using the actual Wilson action.
No condition on the **first** eigenvalue is imposed.
The extra direction in (1) is part of the test on
marked draws. Its scale is immaterial.

There are two ways to handle rank. The first needs
only $R\le C_*$. The second, valid without this
bound, uses the following broad window. Let
$n=\lfloor d/(8h)\rfloor$ and $J_0=n^4$.
Use $t<b\le1$, $b/t\ge128\nu^{-4}$,
$0<\nu\le1$, $\nu^{-1}\le C_*$.
For each union $A$ of at most $M+1$ balls of
radius $64h$, assume that the broad minus space
$P_-=E_{[0,b),-}$ has a subspace of complex
codimension at most $\ell\le C_*$ satisfying
$$
    \|\mathbf1_{A^c}v\|\ge\nu\|v\|
                      \quad\text{for every }v\text{ in it}.         \tag{3}
$$
The subspace can depend on the union, and can
discard directions **in the target itself**.
It need not be built from whole spectral blocks.
In particular a local second eigenvalue bound
as in (2) on $P_-$ gives (3) with
$\ell=2(M+1)$, $\nu=1/2$, by killing the leading
quaternion on each ball and summing the losses.
We can take the union of the two rank alternatives
with common bounds on all costs.
The broad window enters only at large rank in
[Extension](extension.md).

## 4. Conclusion

Fix a measurable event on which these conditions hold
with uniform cost bounds. Let $\mathcal T_{p,r}(I)$
be the Hilbert norm of the full centered coefficient
on $p$ ordinary arguments in $E_+$ and $r$ in $E_-$,
summed in orthonormal complex bases, with the mark
itself uncut. For $r\ge1$ write $\mathcal U_{p,r}(f)$
when **only the last** minus argument is instead
in $1-E_-$. On this event one has, for $p+r\le M$,
$$
 \begin{aligned}
  [\mathbf1_{\mathcal A}\mathcal T_{p,r}(\varnothing)]
       &\le C_*,\\
  [\mathbf1_{\mathcal A}\mathcal T_{p,r}(f)]
      +[\mathbf1_{\mathcal A}\mathcal U_{p,r}(f)]
       &\le C_* L^{-u/8},                                         \tag{4}
 \end{aligned}
$$
omitting the second term when $r=0$.
The event in each line only needs its own test.
The exponential gain beats all the allowed costs.
[Transfer](transfer.md) applies (4) to actual
projected moments and to the original residual at
any fixed displayed degree. The missing global
step is source control off these events.
