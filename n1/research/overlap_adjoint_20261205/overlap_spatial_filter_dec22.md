# A local inverse for the high overlap spectrum at fixed spatial spin

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.

## 1. Measure and an estimate before cutting

Use [short interval §1](overlap_short_slab_entropy_dec22.md) for
the original smooth pure gauge probability $\mathbb P_{\rm g}$,
the thermal probability $\mathbb P_m$ and the spin signs. In particular
$N=32\cdot3^i$, $V=N^4$, $A=N^3$, $\beta/\log N$ lies in a fixed
compact positive interval and time alone is antiperiodic. Keep
$\ell=1+\log\beta$, $s=\ell^{33}/\beta^{3/2}$ and take $m=e^{-N^2}$.
For chirality $\Gamma$, Hermitian Wilson matrix $H$ and the original
half overlap, write
$$
 D=(1+\Gamma\,\mathrm{sign}(H))/2,\quad D_m=m+(1-m)D,\quad
 M=\Gamma D_m,\qquad p_m=|\det M|^{1/2}.
$$
In this calculation $M$ is Hermitian with $\|M\|\le1$. The
positive square root is the original single Majorana weight.
Write $Z_m=\int p_m\,d\mu_\beta$, $Z_{\rm g}=\int d\mu_\beta$
for the unnormalized smooth gauge measure $d\mu_\beta$.
For $T=\beta^6$ and $a=A(\log\beta/\beta)^{6/7}
[1+(6/7)\log(\beta/\log\beta)]$ we will use
$$
 \begin{aligned}
 Z_m/Z_{\rm g}&\ge e^{-CV},\\
 \log(Z_{e^{-T}}/Z_m)&\le C[a+V(1+\log T)/T].
 \end{aligned}                                                       \tag{1}
$$
The first follows from [corner pressure (1)](overlap_corner_pressure_dec19.md)
and the free count below by summing the free negative logarithms
on dyadic bands. The second is [volume sources (1)](overlap_volume_sources_dec22.md)
and $Z_0\le Z_m$.

Put $\omega=s^{1/4}$, eventually in $(0,1)$, and use
$$
 f(x)=\frac{\omega^6}{(x^2+\omega^2)^3}.
$$
With complex multiplicities, off an event of $\mathbb P_m$
probability at most $\exp(-V\beta^{-1-1/440})$,
$$
 \#\{|\lambda(M)|\le v\}\le C V(v^4+u_0^4),\qquad
 \mathrm{Tr}\, f(M)\le C V s,\qquad
                    u_0^2=\log\beta/\beta .                         \tag{2}
$$
Indeed take [rectangle moments (1)](overlap_rectangle_moments_dec13.md)
and [the fourth-power resolution (1)](overlap_resolution_fourth_dec13.md).
The sum of fourth powers of bond errors is at most $CVu_0^4$ on
this event. Apply [reflected bands §2](overlap_sewing_bands_dec20.md)
**on the full lattice**. In detail its proof of (3) there needs
only coisometric site rows, this fourth-power sum, the Wilson
contour and the free count. Here $G=M$ there, the thermal free
momentum has length at least $\pi/N$ and the number of slots of
free modulus $\le v$ is at most $CVv^4$, by the free gap and
the centered grid count. No reflection or new seam is needed.
For the projection of rank $q$ at modulus $\le v$ this gives
$\sqrt q\le C(v+u_0)(q V)^{1/4}$. Use $u_0^4\le s=\omega^4$,
then sum $C V\,2^{4j}\omega^4\,2^{-6j}$ for the bands
$2^j\omega<|x|\le2^{j+1}\omega$, $j\ge0$, besides the count
through $\omega$. This proves (2).

## 2. Local columns

Select any one of the four axes. Variables $X,Y$ are disjoint
sets of links whose endpoints in that cyclic coordinate are at
distance at least $d$ from one another. Let $W$ contain every
other link. Assume
$$
             \beta\ell^2/4\le d\le N/2,\qquad
             k=\lfloor d/200\rfloor .
$$
Work on the product of the two pure conditional supports at fixed
$W$ of positive marginal density. These conditionals are independent
since no plaquette involves both sets. All bounds on operators below
hold at every such pair. Constants are independent of the choice of
sets and spin axis. The Wilson gap and locality used next hold for
the admitted support by [Wilson bounds (2)–(3)](plaquette_low_mode_count.md).

For real $x$ use
$$
 q(x)=\frac1{x+\mathrm i\omega f(x)},\qquad
 j(x)=-\tfrac12\log(x^2+\omega^2 f(x)^2),\qquad Q=q(M).
$$
Then $\|Q\|\le C/\omega$, $\|Q^{-1}\|\le2$ and
$\log|\det Q|=\mathrm{Tr}\,j(M)$. Also
$$
  |1-xq(x)|\le C f(x)\qquad(-1\le x\le1).                            \tag{3}
$$
To see the required analyticity, put $y=x/\omega$. The two
rational functions $y\pm\mathrm i(1+y^2)^{-3}$ have finitely many
zeros and poles, all off the real axis, and grow linearly at
infinity in a fixed strip. Thus on a smaller closed strip of
width $c\omega$ about the real axis the denominator of $q$ has
modulus at least $c'(\omega+|\operatorname{Re} x|)$, also with
the conjugate sign. The log in $j$ extends by adding the logs
of these factors, branches conjugate on the real line. On
$|\operatorname{Re}x|\le2$ its absolute value is at most
$C\ell$, by scaling and the asymptotic linear factors. This
also proves (3) on the real axis.

For each of $q,j,f$ take its matrix function **column by column**
with the following replacements. For column site $v$ compress
$M$ to the ball of graph radius $k$ about $v$, taking the same
spin and color slots. Inside this compression use the degree
$2k-1$ approximation of the Wilson sign
$$
 \mathrm{sign}(H)=\frac H8
 \sum_{j'\ge0\ {\rm powers}} c_{j'}L^{j'},\qquad
 c_{j'}=4^{-j'}\binom{2j'}{j'},\qquad L=1-H^2/64,                    \tag{4}
$$
keeping $0\le j'<k$. Here $1/2\le H^2\le49$ so
$0\le L\le(1-1/128)1$. Denote the resulting truncated full
$M$ by $M_0$. Take the indicated matrix function of the
compression of $M_0$ on that ball, then extend the column by zero.
Denote the three column assemblies by $Q_c,J_c,F_c$ respectively.
Each column depends only on links within $3k+1$ of its center.
For some fixed $C,c>0$,
$$
 \begin{aligned}
 \|Q_c-Q\|+\|J_c-j(M)\|+\|F_c-f(M)\|&\le C e^{-c\omega d},\\
 \|Q_c^{-1}\|&\le 3,\qquad
 |\log|\det Q_c|-\mathrm{Tr}\,J_c|\le C V e^{-c\omega d}.
 \end{aligned}                                                       \tag{5}
$$
The trace of $J_c$ is real since the diagonal comes from Hermitian
matrices. The assembly need not be Hermitian.

Here are details of the uniform passage from columns to (5).
Both $M$ and $M_0$ have spin-color blocks bounded by
$C e^{-c\,\mathrm{dist}(x,y)}$ from (4) and finite propagation,
and $\|M-M_0\|\le Ce^{-ck}$. The same block estimates hold
on compressions. For a distance function from a site, conjugating
these matrices by the exponential of $\alpha$ times this function
changes them by at most $C|\alpha|$ for $|\alpha|\le c/2$.
This follows by the absolute row and column sums with the
additional factor
$|\alpha|\mathrm{dist}(x,y)e^{|\alpha|\mathrm{dist}(x,y)}$.
On the rectangle at imaginary heights $\pm c_1\omega$,
real ends $\pm 3/2$, inside the analytic strip, every
unconjugated resolvent has norm at most $C/\omega$.
The same is true at $\alpha=c_2\omega$ small by the inverse
identity. Hence its blocks are bounded by
$C\omega^{-1} e^{-c_2\omega\,\mathrm{dist}(x,y)}$.

In the contour formulas the full substitution $M\mapsto M_0$
costs $C\omega^{-3} e^{-ck}$ in norm. For the ball replacement
compare the full resolvent column with the resolvent on the
ball and its complement decoupled. Their difference is the
full resolvent times the two crossing blocks times the
decoupled column. This column is zero outside the ball and
has norm at most $C\omega^{-C}e^{-c\omega k}$ beyond its inner
half, by the block bound and polynomial ball growth. On the
inner half the crossing block has norm $Ce^{-ck/4}$ by row
and column sums, decreasing $c$ if needed. Thus the column
error after contour integration is at most
$C\omega^{-C}e^{-c\omega k}$. It also has entrywise decay
$C\omega^{-C} e^{-c\omega\,\mathrm{dist}(x,y)}$ from both
resolvents. Use the geometric mean and sum rows and columns.
Powers of $\omega^{-1}$ are absorbed since $\omega d/\ell\to\infty$
uniformly. This proves the first line of (5), as well as
$$
 \|(Q_c)_{xy}\|\le C\omega^{-C} e^{-c\omega\,\mathrm{dist}(x,y)}.   \tag{6}
$$
For the second line of (5) use
$\|Q^{-1}(Q_c-Q)\|\le C e^{-c\omega d}$, bound each logarithm
of a singular value of $Q^{-1}Q_c$ by twice this error, and
apply the trace bound to $J_c-j(M)$.

## 3. A product restriction and a small trace norm

Partition the sites into those within axial distance $4k$ of
$X$, those within $4k$ of $Y$ and the remaining sites, using
the sets of endpoints. Write $F_c$'s diagonal trace on each
of these three sets separately. At fixed $W$ the three numbers
depend on $X$ alone, $Y$ alone, and neither, respectively.
Require all three to be at most $C_0 Vs$ for sufficiently
large fixed $C_0$. Denote the event by $\mathcal G$.
It is a product restriction. Each diagonal block is positive
semidefinite. By (2),(5), $\mathbb P_m(\mathcal G^c)
\le\exp(-V\beta^{-1-1/440})$ and everywhere on $\mathcal G$,
$\mathrm{Tr}\,f(M)\le C Vs$. Likewise
$\exp(-\mathrm{Tr}\,J_c/2)$ factors into two positive functions
at fixed $W$. By (3),(5) and $\|M_0-M\|\le Ce^{-ck}$,
$$
 \begin{aligned}
 \|M_0 Q_c-1\|_1 &\le C Vs\qquad\text{on }\mathcal G,\\
 \|(M_0 Q_c-1)_{xy}\| &\le C\omega^{-C}
                            e^{-c\omega\,\mathrm{dist}(x,y)}
                            \qquad\text{on all pairs}.
 \end{aligned}                                                       \tag{7}
$$
Here $\|\cdot\|_1$ is the sum of singular values. The first
inequality uses the spectral theorem on $MQ-1$ and the full
dimension only on the exponentially small errors. The second
uses (6) and convolution. Nonzero blocks have distance at most
$3k$, and their link dependence is inside radius $4k$ of their
column site. None of these estimates requires a gap of the
massless overlap on a mixed pair of link assignments.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
