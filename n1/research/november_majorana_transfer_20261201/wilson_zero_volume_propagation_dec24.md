# The zero-mass Wilson inverse and spin windings in unrestricted outer volumes

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, C14.2, C18, D01.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the [cubes (1)–(5)](wilson_zero_volume_cubes_dec24.md)
and [spectrum (1)](wilson_zero_volume_spectrum_dec24.md)
through **6c86a4e93bd6e328bc7fe93af8041976e9275fd8**.
We allow each of the sixteen spin choices on the original
periodic gauge torus. The estimates of those notes persist.
Unit phases cancel on the internal plaquettes, translation
restores the seams by diagonal conjugation, and (5) gives
normalization also on fully periodic spin at zero bare mass.
The thermal choice with periodic spatial spin remains the
physical one. Throughout $0\le m\le1/2592$.

## 1. A trace bound on a single line

On passage of the torus in cubes (3), $K\ge c N^{-2}$
for every unit spin twist. For the restriction $P$ to a
whole coordinate line, with all spin-color entries,
$$
 \boxed{\displaystyle
          \|P u\|^2\le C\langle u,K u\rangle,\qquad
          \|P D^{-1}P\|\le C.}                                     \tag{1}
$$
The first assertion holds also on a fixed number of such
lines with the corresponding constant. Indeed freeze the
coordinate on the line. The scalar $|u|$ on the three
remaining coordinates satisfies
$$
   |u(x)|^2\le \frac{2}{N^3}
      \sum_{y\ {\rm slice\ sites}} |u(y)|^2
       + C\sum_{e\ {\rm slice\ bonds}} |u(y)-T_e u(z)|^2 .
$$
In the last sum $e$ starts at $y$ and ends at $z$. Subtract
the slice mean, use Fourier Cauchy–Schwarz and the bound
$$
    \frac{1}{N^3}\sum_{\substack{k\ne0\\{\rm slice\ frequencies}}}
       \frac1{\sum_{\nu\ {\rm transverse\ axes}}4\sin^2(k_\nu/2)}
       \le C .
$$
For integral frequency radius $j=1,\ldots,2N$ on the centered
lift the shell has at most $C j^2$ points and each inverse
costs at most $C N^2/j^2$. Use the norm difference inequality
as in cubes §2. Sum along the line, paying $2N^{-3}\|u\|^2$
by the lower kinetic bound. For $u=D^{-1}P f$ take the real
part against $u$ and use $\langle u,Ku\rangle\le\|P u\|\|f\|$.
This proves (1).

## 2. Exponential decay after integration at zero

For microcubes of side four use the good test (2) of cubes.
Give a bond cost one when **both** its endpoints are in good
microcubes and zero otherwise. Use the least total cost
$d_*(x,y)$ between two sites and the usual periodic graph
distance $d(x,y)$. For any prescribed fixed $A_1>0$, by
choosing the threshold $b$ sufficiently small in cubes (2),
$$
  \Pr\{d_*(x,y)<d(x,y)/2\}\le C e^{-A_1 d(x,y)} .                  \tag{2}
$$
When the event occurs choose a simple path of length
$n\ge d(x,y)$ with cost less than $n/2$. It needs at
least $n/(4\cdot4^4)$ distinct bad microcubes. Indeed each
zero-cost edge has a bad endpoint, each site is visited
at most once and has at most two path edges. For the
$8^n$ possible walks from $x$ and at most $2^{n+1}$ subsets
of their visited microcubes use the simultaneous bound
$(C b^2)^{n/(4\cdot4^4)}$ in cubes §2. Sum the geometric
series for (2). The same proof with starting point counted
gives probability at most $C V e^{-A_1 N}$ for the existence
of a simple cycle with nonzero winding and cost less than
half its length, since such cycles have length at least $N$.

For a real function $f$ with bond differences at most
$\epsilon/\beta$ times the bond cost in absolute value,
$$
            \operatorname{Re}(e^f D e^{-f})\ge K/2                  \tag{3}
$$
when $\epsilon>0$ is small enough after $b$ is fixed.
In fact the two hops in any direction have norm at most
one, and the absolute quadratic error is at most
$C(\epsilon/\beta)\sum_{x\ {\rm good\ sites}}|u(x)|^2$.
The latter sum counts sites of good microcubes.
Apply cubes (4) at side four and sum on just those cubes.
The same argument works with arbitrary real increments
on the hops bounded by the indicated edge costs, opposite
on the reverse hops. The unperturbed twists may be any
unit phases on seams.

With $f(z)=\epsilon d_*(z,y)/\beta$ and the full-period
passing event $G$ of cubes (3), (1) and (3) yield
$$
     \|D^{-1}(x,y)\|\le C e^{-\epsilon d_*(x,y)/\beta}
                               \quad\text{on }G .                   \tag{4}
$$
Use (1) for the individual sites at both ends of the inverse
of the conjugated operator. Indeed for right side supported
at $y$ with norm one, its solution $u$ satisfies
$\langle u,Ku\rangle/2\le |u(y)|\le C\langle u,Ku\rangle^{1/2}$,
which also bounds $|u(x)|$. Undo the conjugation.

For every $1\le p'\le\beta$, under either probability,
$$
 \boxed{\displaystyle
    \big(\mathbb E\|D^{-1}(x,y)\|^{p'}\big)^{1/p'}
                    \le C e^{-c d(x,y)/\beta}.}                    \tag{5}
$$
Use (2) in (4). On $G^c$ the full inverse has $2p'$ norm
at most $C N^2$ by integrating the small-$t$ bound of
spectrum (1) with the whole support, as in series §3.
Multiply by $\Pr(G^c)^{1/(2p')}\le e^{-A V/(2p')}$.
This is absorbed in (5) since $d(x,y)\le2N$.
In particular the physical undivided pair divided by $Z_1$
has this bound in integrated absolute value at $p'=1$,
even on multiplying by a measurable unit gauge observation.

## 3. Moving the spin seam only through sites with a local lower bound

Use two spin choices $\eta,\xi$ differing on one axis.
For their original divided Pfaffians $p_\eta,p_\xi$ and
vacua $Z_\eta,Z_\xi$,
$$
 \boxed{\displaystyle
     \frac1{Z_\eta}\int|p_\eta-p_\xi|\,d\mu_{\rm g}
                      \le C e^{-c N/\beta}.}                       \tag{6}
$$
This includes the fixed-spacing order of volumes. Compare
[the earlier signed annulus argument §4](wilson_moving_exclusion_dec15.md),
blob **1404a44f59046f1b6c84db17166b9c9de54104bd**.
Here the mass is nonnegative and the distance need not
be a fixed multiple of every edge.

Work on $G$ minus the exceptional cycles in §2. For an
oriented edge $e$ let $s_e$ be its signed crossing of the
chosen seam, zero off that seam, and let $w_e$ be its
cost from §2. For any real $l$ with
$|l|\le\epsilon N/(2\beta)$ one can choose a periodic
real function $f$ with
$$
           |l s_e+f(x)-f(y)|\le \epsilon w_e/\beta
                            \quad(e:x\longrightarrow y).           \tag{7}
$$
In fact the directed lengths $\epsilon w_e/\beta+l s_e$
have no negative cycle. A simple cycle of nonzero winding
has cost at least half its length, while the absolute
seam sum is at most its length divided by $N$.
Cycles of zero winding already have nonnegative sum.
Decompose any closed walk at repeated vertices. Take $f$
to be the least directed length from a fixed site. A simple
minimizer exists, and the two directed triangle inequalities
give (7).

Insert a phase and modulus $z$ on that seam, with inverse on
the reverse hops and other signs fixed. For $\log|z|=l$
the diagonal similarity with $e^f$ gives exactly the increments
in (7). Thus (3) excludes determinant roots on the whole
annulus. Write $R=e^{\epsilon N/(2\beta)}$.
The determinant is a Laurent polynomial in $z$,
with exponents between $-12N^3$ and $12N^3$ by the rows
of the seam. Factor out a monomial and the at most $24N^3$
nonzero roots. Each root $r$ has $|r|\le1/R$ or $|r|\ge R$,
so
$$
       \left|\log\left|\frac{1-r}{-1-r}\right|\right|
                 \le \log\frac{1+1/R}{1-1/R}\le C/R .
$$
The monomial has constant modulus on the unit circle.
Both real Pfaffians are positive on this event. Taking
half the log bound proves $|p_\eta-p_\xi|\le C N^3 p_\eta/R$
there. All good tests were independent of the sign choice.
The excluded event has probability $\le C e^{-cN}$ in each
of the two own laws by (2) and cubes (3). Therefore
$$
  |Z_\eta-Z_\xi|\le\int|p_\eta-p_\xi|\,d\mu_{\rm g}
       \le C N^3 Z_\eta/R+C e^{-cN}(Z_\eta+Z_\xi).
$$
Absorb the last term involving $Z_\xi$ to get $Z_\xi\le2 Z_\eta$
eventually. Substitution gives (6) since $\beta\le4\log N$.
Telescope for any two choices. This compares all spin signs
in the stated nonnegative mass interval. The argument uses
(3) and supplies no extension across the negative critical
interval.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
