# A spatial cutoff with two integrable commutator estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [minors (1)–(3)](overlap_charged_minors_dec25.md)
at **72e3e95dbbce689ffd6ec0061a277aa4497efa6e**.
Fix two closed physical sets $A,B$ at distance at
least $\Delta>0$, and the fixed period $d$. Write
$\|T\|_q=(\operatorname{Tr}|T|^q)^{1/q}$ for
the Schatten norm, $q=2,4$, so $\|T\|_2$ is
the Hilbert–Schmidt norm. For a scalar site
multiplier $\phi$ put $\delta T=[\phi,T]$.

There exist on each invertible draw a Hermitian
matrix $R_0$ and a multiplier $0\le\phi\le1$ equal
to zero on $A$ and one on $B$, with
$$
 \boxed{\displaystyle
      \mathbb E_0\big(\|R-R_0\|_2^2+\|\delta^2 R_0\|_2^2+
                                      \|\delta R_0\|_4^4\big)
                          \le C_{d,\Delta}.}                        \tag{1}
$$
All choices may depend on the links. In particular
$\phi$ is not a deterministic choice inserted in any
marked integration. We make the construction **after**
those integrations have supplied the estimates on the
positive measures.

## 1. One scalar coordinate

Let $t(x)$ be the distance to $A$. It is
one-Lipschitz, zero on $A$ and at least
$\Delta$ on $B$. Choose four closed intervals of
equal length $\ell=\Delta/12$ inside $(0,\Delta)$
with gaps at least $\ell$. For example take
$[(2j-1)\ell,2j\ell]$, $1\le j\le4$.
Use their inverse images under $t$ as $S_j$ in
minors (3), with $p=21/10$ and $k=4$.
The constants are uniform for such sets with
fixed $d,\Delta$: smooth majorants for the
regions in [slabs §1](overlap_charged_slabs_dec25.md)
are obtained by convolving the indicator of
a fixed small enlargement with a nonnegative
smooth kernel in a still smaller ball. Their
derivative bounds use just the gap and period.
Use the selected $S_*$ and $R',Y$ in minors (3).
Write $I$ for the selected interval and $I_0$
for its central half. The planned increase of
$\phi$ is confined to $I_0$.

Choose $\rho_0=\min(\ell/8,1/2)$ and
$\rho_j=2^{-j}\rho_0$ for $j\ge0$.
Delete in $R'$ all entries with
$|t(x)-t(y)|>\rho_0$ on the full torus.
They cost at most
$$
       \rho_0^{-p}\sum_{\substack{x,y\\\mathrm{ordered\ sites}}}
                              r(x,y)^p\|R(x,y)\|_2^2
$$
in squared norm, since trimming only reduces
the squared norms of the individual blocks.
The expectation is bounded by
[distance (7)](overlap_charged_distance_dec25.md).
Within $S_*$ group remaining entries with
positive coordinate difference magnitude into
shells $\rho_j/2<|t(x)-t(y)|\le\rho_j$.
Denote the matrix of the $j$th shell by $T_j$,
zero elsewhere. Then
$$
             \|T_j\|_2^2\le4(2/\rho_j)^p Y .                       \tag{2}
$$
An entry with coordinate difference at most
$\rho_0$ and at least one endpoint outside
$S_*$ will have zero commutator by the margin
of $I_0$ inside $I$. So will an entry with
equal coordinates.

## 2. Shells and intervals of constancy

In shell $j$ set $\rho=\rho_j$ and use half-open
bins $[i\rho,(i+1)\rho)$ on the real $t$ axis.
The nonzero row and column bin blocks of $T_j$
have bin displacement $-1,0,1$. Call a block
large if its Hilbert–Schmidt norm exceeds
$\rho^{-9/10}$. By (2) there are at most
$4\cdot 2^p Y \rho^{18/10-p}$ such blocks in
that shell. Cover both bins of each large block
by their closed convex hull, of length at most
$2\rho$. For any $J\ge0$ the total length for
shells $j\ge J$ is at most
$$
       8\cdot2^p Y\sum_{\substack{j\ge J\\\mathrm{shells}}}
                \rho_j^{7/10}
            = C_*Y\rho_J^{7/10},
      \qquad C_*=\frac{8\cdot2^p}{1-2^{-7/10}}.                    \tag{3}
$$
Take the least $J\ge0$ such that
$C_*(1+Y)\rho_J^{7/10}\le\ell/4$.
Let $E$ be the union of those hulls for shells
$j\ge J$. Using Lebesgue length on the real
axis, set
$$
       \phi(x)=
          \frac{|(I_0\setminus E)\cap(-\infty,t(x)]|}
               {|I_0\setminus E|}.
$$
The denominator is at least $\ell/4$.
Thus the multiplier is $4/\ell$-Lipschitz
as a function of $t$, has the two endpoint
values, and is constant across each large
block of every retained shell. The selection
and all finite sums can be made measurably.
At any finite cutoff only finitely many shells
contain entries.

For $R_0$ delete the shells with $j<J$ within
$S_*$ in addition to the first deletion. These
are symmetric operations preserving Hermiticity.
By (2), the second deletion costs in squared norm
at most
$$
       C Y\rho_J^{-p}
          \le C_{d,\Delta} Y (1+Y)^3 ,                              \tag{4}
$$
since $p/(7/10)=3$ and $J$ was the least
permitted index. At $J=0$ the second deletion
is empty. Minors (3) gives the needed fourth
moment of $Y$. The initial trimming itself
has bounded expected squared norm there.
The squared norm of the sum of the three
changes is at most three times the sum of
their squared norms.

## 3. Norms of the retained commutators

For the second commutator use the entrywise
factor $|\phi(x)-\phi(y)|^2$. Its squared norm
is at most $C_{d,\Delta}Y$ by minors (3)
since $4>p$ and the only contributing entries
are in $S_*$. For the first commutator take a
single shell. Each surviving bin block $U$
of $\delta T_j$ satisfies
$$
   \|U\|_2\le (4/\ell)\rho\,\rho^{-9/10},
       \qquad
   \sum_{\substack{U\\\mathrm{bin\ blocks}}}
                \|U\|_2^2\le(4/\ell)^2\rho^2\|T_j\|_2^2 .
$$
The large blocks have zero commutator. At
one fixed displacement, blocks have mutually
orthogonal row spaces and mutually orthogonal
column spaces, so the fourth powers of their
Schatten four norms add. Use $\|U\|_4\le\|U\|_2$
and the triangle inequality over three
displacements. It follows that
$$
 \begin{aligned}
    \|\delta T_j\|_4^4
       &\le 27\max_U\|U\|_2^2
               \sum_{\substack{U\\\mathrm{bin\ blocks}}}\|U\|_2^2
        \le C_\Delta Y\,\rho_j^{2/10+2-p}
         = C_\Delta Y\,\rho_j^{1/10},\\
    \|\delta R_0\|_4
       &\le C_\Delta Y^{1/4}
                 \sum_{\substack{j\ge J\\\mathrm{shells}}}
                       \rho_j^{1/40}
        \le C'_\Delta Y^{1/4}.
 \end{aligned}                                                      \tag{5}
$$
This proves (1). The argument needs neither
a fourth moment of the untrimmed propagator
nor translation invariance of the selected
region. The two-norm bound on $\delta R_0$
itself could still grow with the cutoff.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
