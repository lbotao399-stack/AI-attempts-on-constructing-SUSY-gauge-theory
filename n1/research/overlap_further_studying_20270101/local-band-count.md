# Counting the low spectrum at a terminal site

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This is a deterministic estimate on
actual lattice projections. It applies to the ordinary half overlap
on the patch in [Periodic band](periodic-band.md), and to the
terminal stationary graph under the local symbol estimates stated
there. Use unscaled lattice units on a torus of side $n$. The
estimate does not involve a normalized gauge integral.

Write $P_\pm$ for chirality and
$D=P_+ F+P_-(1-F)$ for the Dirac matrix of the quaternionic
orthogonal projection $F$. Let $P_\lambda=1_{[0,\lambda]}(|D|)$.
Assume the following uniformly in the incoming depth.

1. The comparison translation-invariant symbol $D_0(p)$ on the
   integer lattice vanishes at the origin and has smallest singular
   value at least $c|p|$ on the centered cube. Its kernels have a
   common exponential bound.
2. In a fixed finite atlas, use smooth cutoffs $\chi$ equal to
   one in smaller charts covering the torus. In a local frame,
   with cutoff output extended by zero to the integer lattice,
   \[
        \|D_0(\chi u)-\chi D u\|_\infty\le C n^{-1}\|u\|_\infty .    \tag{1}
   \]
   Here $\|\cdot\|_\infty$ is the maximum of site norms. Cutoffs
   have a fixed positive margin in unit-torus coordinates.

For the link patch one may in fact take chord errors
$\le c_0 n^{-2}$ at *every* link with $c_0$ fixed. The smooth
connection uses charts with edge transport differing from one
by $O(1/n)$ there. The perturbed plaquette chords are
$O(n^{-2})$ by telescoping four links. Transport on a path of
length $j$ inside the chart costs $O(j/n)$ relative to identity.
Moving the cutoff past the free matrix has the same first-moment
bound. Tails beyond a chart margin are exponentially small.
The path comparison error $O_L(n^{-2})$ in absolute sums of
[Band (1)–(4)](../mass_gap_20261227/gap_twisted_band_dec27.md)
is absorbed into (1) for $n$ sufficiently large after the
fixed ratios. The same path argument works outside the
support of the cutoff by its Lipschitz bound. In particular
the constant in (1) can be chosen before the ratios when
the free symbol bounds are uniform before them.

The widening of the patch also preserves the rank and gap
argument of Periodic band §3. On a path of length $j$ the
new perturbation costs at most $Cj c_0 n^{-2}$, so both
the sample and adjoint tests of order $n^{-2}$ are preserved.
The transport error proof for the half overlap uses only
the plaquette bound. For the terminal graph this conclusion
uses the same curvature and full-period estimates uniformly
on that enlarged patch. Alternatively retain the smaller
patch if only its comparison is available.

## 1. A uniform estimate on the whole subspace

For $0\le\lambda\le1$ one has
\[
 \begin{split}
   \|P_\lambda\|_{2\to\infty}&\le C(\lambda+n^{-1})^2,\\
   \operatorname{tr}P_\lambda(o,o)&\le C(\lambda+n^{-1})^4,\\
   \operatorname{rank}P_\lambda&\le C(1+n\lambda)^4 .                \tag{2}
 \end{split}
\]
In particular these bounds require no information on the
number or shape of the exact zero modes.

For the proof choose a smooth low frequency cutoff $\chi_b$
equal to one on $|p|\le b$ and zero beyond $2b$, obtained
by dilation, with $b$ small. Its multiplier maps $\ell^2$
to $\ell^\infty$ with norm $\le Cb^2$ by Plancherel. Put
$T_b=(1-\chi_b)D_0^{-1}$. Then
\[
      \|T_b\|_{\infty\to\infty}\le C/b .
\]
Indeed on a dyadic annulus of radius $r$ the inverse symbol
has derivatives through order six bounded by $C_j r^{-1-j}$
by differentiating the inverse. Localize with cutoffs with
derivative costs $C_j r^{-j}$. The kernel at separation $x$
is bounded by $C r^3(1+r|x|)^{-6}$ by integration by parts
in a largest coordinate. This costs $C/r$ in absolute sum.
Sum over dyadic radii from $b$ upward, handling the smooth
outer torus region at fixed cost. This proves the estimate
on the integer lattice and uses no replacement of the
interacting projection by periodic plane waves.

Write $S=\|P_\lambda\|_{2\to\infty}$. The matrix $D$ is
half the identity plus half a product of two involutions,
hence normal. For a unit vector $u$ in the band, $Du$
is in the same band, of norm at most $\lambda$. In particular
$\|Du\|_\infty\le\lambda S$. In each chart apply
$\chi u=\chi_b(\nabla)(\chi u)+T_b D_0(\chi u)$, where the
first term denotes the low multiplier. By (1), taking the
supremum gives
\[
                 S\le C b^2+C' b^{-1}(\lambda+n^{-1})S .
\]
Take $b=2(C'+1)(\lambda+n^{-1})$. When this exceeds the
cutoff range use $S\le1$ with a larger fixed constant.
This proves the first estimate. The second follows by
squaring the evaluation matrix and taking its trace in
the fixed site dimension. Summation proves the last.
Estimating $\|Du\|_\infty$ by $\lambda$ alone would lose
the fourth power in this proof.

For a zero mode of norm one the same proof gives in the
local frames, for lattice displacements $1\le |v|\le c n$
within a smaller chart,
\[
   |u(o+v)-u(o)|\le C n^{-2}
               \frac{|v|}{n}\big(1+\log(n/|v|)\big).                \tag{3}
\]
Use $b$ of order $1/n$. The low term costs
$C b^2 b|v|$. On a dyadic annulus the translated difference
of the kernel has sum bound $C\min(1,r|v|)/r$, by the
same derivative proof when $r|v|\le1$ and the triangle
inequality otherwise. Sum against
$\|D_0(\chi u)\|_\infty\le C n^{-3}$ from (1) and (2).
Parallel transport along a path of length $j$ adds at most
$C n^{-2}j/n$ for a path inside the chart.

## 2. Costs on the orthogonal complement of the kernel

Require now the additional bound $|D|\ge c_1/n$ on that
complement, as proved on the patch in Periodic band §3
under its symbol hypotheses. Use the inverse zero on the
kernel. For a unit coordinate $e$,
\[
   \langle e, |D|^{-s} (1-P_0)e\rangle
   \le \begin{cases}
      C_s & 0<s<4,\\
      C(1+\log n) & s=4,\\
      C_s n^{s-4} & s>4 .
   \end{cases}                                                       \tag{4}
\]
Indeed in a nonempty positive dyadic shell of upper endpoint
$r$ the local mass is at most $C r^4$ by (2) and $r\ge c_1/n$.
The series in $r^{4-s}$ proves the claim. At $s=2$ this
supplies both row and column bounds for the reduced graph
$X$ by Band (8). At zero (2) supplies the site bound
$C n^{-2}$ for the missing frame. No estimate on individual
continuum eigenfunctions has entered either bound.

Also, for $0<\sigma_j\le1$ all the nonzero singular values,
\[
               \prod_j\sigma_j\ \ge\ \exp(-C n^4).                 \tag{5}
\]
In fact $-\sum_j\log\sigma_j$ equals the integral of
$\operatorname{rank}(P_r-P_0)$ against $dr/r$ from $c_1/n$
to one. The rank is bounded there by $C n^4 r^4$.
In particular the positive reduced determinant $A(U)$
of Band (9) is at least $\exp(-C n^4)$. To see the
comparison, take the polar decomposition of $1+C_0$
from the occupied frame to the graph space. Its positive
factor is $(1+C_0^*C_0)^{1/2}\ge1$. The nonzero singular
values of the subsequent plus projection on the graph
are among those in (5), since $DD^*$ on plus spin is
$P_+ F P_+$. The possible zero directions here are missing
output directions. With the rank in Band (5) the rectangular
plus projection onto their complement is invertible. Omitting
other factors at most one can only increase the product.
Paired orientations fix its sign. This replaces the cost
$(c/n)^{6n^4-4}$ even if one keeps the original link radius.
