# Original thermal Wilson sources on growing windows through the critical interval

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08.5, D02, B09 and D10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **4bb467e6556d77bee45a4892f8b6db79bfe1d170**.

## 1. The observed variables and original normalization

Use [the periodic cylinder (1)–(3)](wilson_cylinder_transport_dec22.md)
with $L_1\ge L_*(N)$, $\beta=4/g^2$ with $\beta/\log N$ in a
compact positive interval. Use **every** real $m\in J\Subset(-1,\infty)$,
including the entire mass cap $|m|\le1/2592$ when contained in $J$.
Use the physical divisor $Z_1$ throughout, keeping the negative
exponent, the original charge division and spin signs. Let
$b=3^i$ divide both $N,L_1$ with $N=nb$, $n\ge2$.
Take the exact time-first ternary tree of
[successive kernels (1)–(4),(9)–(10)](../stage30_20261124/wilson/exact_blocking.md)
and the two polynomials $P=H,U$ of
[terminal forest (2)](wilson_holonomy_forest_dec21.md), with their
displayed Gaussian factors removed. In particular
$$
 M_X=b^{-5/2}\sum_{\substack{u\in bX+\{0,\ldots,b-1\}^4\\
                                   \mathrm{fine\ sites}}}
       \operatorname{Ad}(U_{\rm root\leftarrow u})\,\lambda_u .
$$
The notation includes the inherited spin signs. Retain all twelve
coordinates at any requested set of cells $\mathcal D$. In $H$ set
other tags to zero. For the density $U$ integrate the other fields
with the full normalized kernels before taking out the Gaussian on
$\mathcal D$. Thus the sum over mean subsets in that formula uses
only these cells. There is no determinant or conditioning on the
unobserved part.

Choose a set $\mathcal A$ of coarse spatial cells. Write
$v=n|\mathcal A|$. Over each of these cells and all its $n$
times observe the four outgoing terminal products. Alternatively
observe its outgoing spatial products and every fine temporal
link in its spatial footprint, at all times. Keep probability Haar
on exactly the observed variables. The means can be anywhere,
including outside these blocks. Write $\|\cdot\|_r$ for the sum of
suprema of coefficient moduli over these variables, weighted by
$r_X\ge0$ for each occurrence at cell $X\in\mathcal D$. Let $\bar P$
integrate the observed gauge variables. Use zero cost off $\mathcal D$
and, on it, put
$$
 t_X=\frac{\beta^2}{\sqrt b}
    \begin{cases}r_X & (H),\\ 1+r_X &(U).\end{cases}
$$
For some $A,C,c>0$, $b\ge A\beta$ and $\max_X t_X\le 1/A$, uniformly
for sufficiently large $N$,
$$
 \boxed{\begin{aligned}
  \|\bar P-1\|_r
   &\le \exp\!\left(C\sum_{X\in\mathcal D\ \mathrm{cells}}t_X^2\right)-1,\\
  \|P-1\|_r
   &\le\exp\!\left[C\left(v e^{-cb/\beta}
              +b^3|\mathcal A|e^{-cN/\beta}
              +\sum_{X\in\mathcal D\ \mathrm{cells}}t_X^2\right)\right]-1 .
 \end{aligned}}                                                       \tag{1}
$$
The term with $b^3$ may be omitted when observing only terminal
products. With no gauge observations the first estimate holds
already for $b\ge\beta$ at the same small radii. There is no
growth in the **unobserved** length $L_1$.

## 2. Counting only observed Fourier variables

Use [moving terminal §§1–3](wilson_moving_terminal_dec21.md) with
[temporal arrays §§2–5](wilson_holonomy_arrays_dec21.md) at the input
main. We detail the changes of geometry, normalization and support.

Unobserved outgoing labels and extra circle labels are zero by Haar
integration. On the observed columns the independent rotation of
each nonroot vertex gives exactly the terminal temporal products
and the conjugacy classes of the additional circles. This remains
true at the boundary of the observation since no mean has a free
index at a nonroot vertex. Densities are continuous by solving
for one link on each observed disjoint product, with every
observed fine link held fixed in the second observation.

Split the whole product into its disjoint arms and fuse the
overlaps with selected circles as in terminal forest §§2–3 and
temporal arrays §3. The time-first paths, their subpaths and
every split circle arc have the required monotonicity and
straight pieces. Each spatial span is at most $b$ and each full
time winding is split into strictly shorter arcs. Thus apply (3)
of the cylinder transport **once** after the splits. Its dimension
factors are exactly of the form permitted in those two counts.
The additional factor two charges the sum over all nonempty terms
once. The empty coefficient with no observed label and no mean
is exactly one in physical units.

In detail the nonzero mean counts $p\le12$ at zero outgoing
labels cost $C t_X^p(\beta/b)^{2(p\bmod 2)}$ in the unrestricted
position count, by at most $\lfloor p/2\rfloor$ mobile components
in terminal forest (5). With one anchored occurrence or a nonzero
outgoing list the bound is $C t_X^p(\beta/b)^{4-2(p\bmod2)}$
by the count with at most $\lfloor(p-1)/2\rfloor$ mobile
components or the long-arm tail. Empty cells with a nonzero
outgoing list cost $C e^{-cb/\beta}$. These powers include the
$1+r_X$ for every occurring mean in $U$, including terms contracted
into its constant. With all Fourier labels zero a single occurrence
vanishes by the independent root rotation. This gives the first
bound of (1), absorbing the factor two by $2(e^s-1)\le e^{2s}-1$
for $s\ge0$.

For terminal lists mark cells of nonzero outgoing label and the
zero-outgoing cells with an incident incoming label and an anchored
occurrence, as in moving terminal §2. A terminal edge cannot
return to its starting cell, and different incoming directions
at one vertex have different origins since every period has at
least two cells. Thus every mark has a neighbor within distance
two, except beside the selected blocks below. The graph degree
is bounded also on the long circle. The bound on each marked
price is
$$
  C\left(\mathbf1_{\{\text{observed origin}\}}e^{-cb/\beta}
                             +(\beta/b)^2 t_X\right).
$$
The exponential term is absent outside the observed origins,
even at a marked incoming endpoint. All unmarked prices are at
most $1+C t_X^2$ after removing terms forbidden by the independent
root rotations. The connected-set count in moving terminal §2
therefore costs at most
$C(v e^{-cb/\beta}+(\beta/b)^4\sum_{X\in\mathcal D\ \mathrm{cells}}t_X^2)$
in the log majorant.

There are at most $b^3|\mathcal A|$ available fine circles. On each
of the paid circles, temporal arrays (3) costs $C e^{-c N/\beta}$
because $n=N/b$ and $b\ge A\beta$. The other selected columns lie
in at most $|\mathcal A|$ blocks, each containing $n$ time cells.
For each cell the count with six forced occurrences or a long
arm is at most $C(e^{-cb/\beta}+(\beta/b)^{12}t_X^6)$ by moving
terminal (6). In particular for $6\le p\le12$ the six-site term,
including the radius and up to a fixed factor, is
$$
    \beta^{4p}(b/\beta)^{2(p-6)}
        \left(\frac{t_X}{\beta^2 b^2}\right)^p
        =(\beta/b)^{12} t_X^p\le(\beta/b)^{12}t_X^6 .
$$
For $A\beta\le b<\beta^4$ we keep this scaled expression. For
$b\ge\beta^4$ it also gives $C\beta^{24}/b^{15}$ at bounded
radii. The scaled estimate in both regimes pays the fixed number
of possible isolated marks within distance two, on increasing $C$. Increase $A$ to
keep each price at most one. Use the first two factors of each
product, bounding them by half the sum of their squares. Summing
over available blocks costs
$C(v e^{-cb/\beta}+(\beta/b)^{24}\sum_{X\in\mathcal D\ \mathrm{cells}}t_X^{12})$.
All these counts bound absolute coefficients **after** the signed
integration. Multiplying their numerical majorants, subtracting
the single empty term, and absorbing the common two proves (1).

## 3. A joint four-direction limit of these tests

Let the physical spacing be $a$ with $R=ab$ bounded. For integrated
rows $f_j$ with tag radii $r_j$ use the actual fields
$R^{-3/2}\chi_b$ and cell measure $R^4$. In $H$ take
$r_X=R^{5/2}\sum_{j\ {\rm rows}}r_j\|f_j(X)\|_1$ where the entry
norm is the sum of the twelve absolute coefficients. Then
$$
 \sum_{X\in\mathcal D\ \mathrm{cells}}t_X^2
   =a\beta^4\sum_{X\in\mathcal D\ \mathrm{cells}}R^4
                         \left(\sum_{j\ {\rm rows}}r_j\|f_j(X)\|_1\right)^2 .
                                                                    \tag{2}
$$
The same substitution bound holds with deterministic majorants for
rows depending on the observed array. At bounded squared test norm
on the right, the original Gaussian with $c_b=(1-b^{-1})/2$ costs
at most $\exp(C R)$ by moving terminal §4. Thus (1) times this
factor controls the full difference from that Gaussian, including
all contacts. It applies against every bounded Borel spectator
on the observed array of modulus at most one.

For instance choose
$$
  a=(36\cdot3^j)^{-1},\qquad N=36\cdot3^{2j},\qquad
  \beta=4\log N,\qquad b=3^j,\qquad L_1\in N\mathbb N,\quad
                            L_1\ge L_*(N).
$$
The three short physical lengths are $3^j$ and the fourth is
at least $3^j$. For any fixed polynomial bound in $N$ on
$|\mathcal A|$ the two gauge costs in (1) are smaller than every
fixed inverse power of $N$. For (2) the complete difference is
at most $C a\beta^4$. In the unintegrated density on any fixed
number of cells and bounded radii the error in $U$ is at most
$C\beta^4/b$. Restore its full factor
$c_b^{6|\mathcal D|}\exp(-\chi_b^T C\chi_b/(2c_b))$ on those cells.
All statements use the same $L_1$ for the whole mass cap,
the two observations and every choice of tests.

This supplies a joint sequence for the original retained tree fields
including the interval left by [one-loop exclusion (2)](wilson_orbit_window_dec22.md).
The Gaussian comparison for these thin transports gives no
renormalized local composite estimate or non-Gaussian interaction
witness. The cubic Ward quotient, its interacting root, and the
normalization of the complete running local source functional
remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
