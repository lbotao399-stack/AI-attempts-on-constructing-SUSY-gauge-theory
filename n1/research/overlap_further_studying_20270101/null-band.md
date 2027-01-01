# An odd closed field near the null ray of one supercharge

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the same physical energy, locality
and supersymmetry inputs as [Spatial primitive §1](spatial-primitive.md).
This argument needs no assumption on the chiral square, the spectrum
above the vacuum or the multiplicity of the vacuum. It concerns the
actual supercharge on the reconstructed space and its graded
commutator on operators. The primitive uses spectral projections.

## 1. The small denominator

Choose physical units and spatial axes so that
\[
        Q^2=0,\quad \{Q,Q^*\}=a L,\quad L=H-P_3,\quad a>0 .
\]
This follows for a fixed component from
[Forward cone (30)](../overlap_adjoint_20261205/overlap_forward_cone_dec26.md).
All supercharges commute with the spectral projections of energy
and momentum. Write $F_s=1_{[0,s]}(L)$.

**Proposition.** Suppose $B$ is an odd compactly smeared field with
$\delta_Q B=0$ and
\[
               \partial_3 B=\delta_Q D                                \tag{1}
\]
for an even compactly smeared field $D$. Here the derivative is
under spatial translation. Finite linear combinations are allowed.
For every $k$ and sufficiently large $m$ there is a bound
\[
             \|F_s B F_s\|_{k,m}\le C_k s^{5/8},\quad 0<s\le1.        \tag{2}
\]
There is an even operator $G$ from $\mathcal D_\infty$ to itself
with the same kind of graph bounds and
\[
                       \delta_Q G=B .                                \tag{3}
\]
Its piece coming from $L$ below $s$ on both sides has norm
$O(s^{1/8})$ in the dyadic construction below. The adjoint
construction is valid on the same domain.

The basic cost of inverting $Q$ at scale $s$ is $s^{-1/2}$. A
transverse momentum box applied to the odd field alone gives
$s^{1/2}$, which is insufficient for summation. We use the odd
locality estimate twice on different fields, on opposite sides
of a longitudinal transfer threshold.

## 2. Proof of the exponent

In the estimate first cut both sides further to $H\le A$, $A\ge1$.
Constants below are bounded by fixed powers of $1+A$.
On the joint spectral region
\[
     |\mathbf P_\perp|^2\le H^2-P_3^2\le 2As .
\]
Thus when multiplying the transfer $k=\mathbf P_{\rm out}-
\mathbf P_{\rm in}$ by smooth cutoffs we can insert a transverse
box of width $C\sqrt{As}$ equal to one on a neighborhood of all
possible transfers. On a longitudinal shell $|k_3|\asymp t$, the
inverse Fourier transform of the combined smooth cutoff has
$L^2$ norm at most $C(As)^{1/2}t^{1/2}$ by Plancherel. The same
bound applies on a low interval of width $O(t)$. Division by
$ik_3$ on a shell costs a further $C/t$, with either sign
convention for translation. These multiplier identities follow
on finite bands by integrating spatial translations. The cutoffs
are smooth on the full transfer support wherever used.

Fix $t_0=s^{1/4}$. On the low interval $|k_3|\lesssim t_0$,
apply [Spatial primitive (4)](spatial-primitive.md) to $B$.
It costs, up to the stated polynomial,
\[
                         \sqrt{s}\sqrt{t_0}=s^{5/8} .                \tag{4}
\]
For the rest use a smooth dyadic partition at scales
$t=2^j t_0$, $j\ge0$. By the physical algebra the derivative
$\partial_3 D$ is a fixed sum of outer supercharge variations of
**odd local** fields $D_b$, each an inner variation of $D$.
Consequently
\[
                \partial_3^2 B=\sum_b c_b\,
                        \delta_Q\delta_{Q_b} D_b .                    \tag{5}
\]
This uses (1) once. The second derivative uses all the charges,
which have norm at most $C\sqrt A$ on the energy band. Crucially
the **outermost** charge in (5) is the given $Q$, of norm at most
$\sqrt{as}$ there with the $L$ restriction. The two variations
commute with multiplying the transfer by the smooth cutoffs.
Apply the odd estimate to $D_b$ with the shell divided by the
square of the longitudinal frequency. The cost is at most
\[
        C(1+A)^p \sqrt s\,\sqrt s\, t^{1/2} t^{-2}
                        = C(1+A)^p s\,t^{-3/2} .                     \tag{6}
\]
The series starts at $s\,t_0^{-3/2}=s^{5/8}$. Equations (4)–(6)
prove the band estimate. They also apply to every
$\operatorname{ad}_H^j B$ with the same power $p$ and constants
depending on $j$. Indeed a commutator differentiates only a smooth
test, and the exponent of the input energy in Operators (5) for
$k=0$ is fixed for each of the finite list of fields.

To remove the extra band cut take the blocks of input and output
energy in unit intervals $[n,n+1)$ and $[b,b+1)$. The block norm
is at most
\[
              C_j (1+b+n)^p (1+|b-n|)^{-j}s^{5/8}.                  \tag{7}
\]
For intervals separated by at least one use the commutator
bound $j$ times. Explicitly the inverse of $X\mapsto H_b X-X H_n$
for $b\ge n+2$ is integration of $e^{-tH_b}X e^{tH_n}$ from
zero to infinity, of norm at most $(b-n-1)^{-1}$. Reverse the
roles with a minus sign for $n\ge b+2$. On neighboring intervals
use the original bound. Since $1+b\le(1+n)(1+|b-n|)$, after
weighting the two sides take $m\ge k+p$ and $j>p+k+2$.
The block row and column sums are bounded by $C_k s^{5/8}$.
This proves (2).


## 3. Operator inverse on dyadic pieces

Set $D_s=F_s-F_{s/2}$ and
$R_s=Q^*(aL)^{-1}D_s$ with inverse only on this shell.
Then $\delta_Q R_s=D_s$, and
$\|R_s\|\le \sqrt{2/(as)}$, also conjugated by any energy power.
For odd closed $B$ define
\[
        G_s=R_s B F_s-F_{s/2}B R_s .
\]
Hence
\[
   \delta_Q G_s=D_s B F_s+F_{s/2}B D_s
                  =F_s B F_s-F_{s/2}B F_{s/2},\qquad
   \|G_s\|_{k,m}\le C_k s^{1/8}.                                    \tag{8}
\]
Both terms use the doubly compressed estimate (2). Summing over
$s=1,1/2,\ldots$ gives $F_1 B F_1$ after variation. The missing
part is obtained from $R_>=Q^*(aL)^{-1}(1-F_1)$ by adding
$R_> B-F_1 B R_>$. All these operators preserve the smooth domain.
The estimates for a larger output power and for a larger input
power allow passage of the charge through the sum in every graph
norm. Applied to $B^*$ and $Q^*$ the proof of (2) is the same.
Taking adjoints in the absolutely convergent expressions on
smooth vectors therefore gives an adjoint on this domain.
This proves (3) including possible null momenta and the vacuum.

### Application

For the candidate $Y$ at weight $5/2$ if closed, (1) holds by
[Spatial primitive §3](spatial-primitive.md). This includes any
value of $\xi$. The same reasoning applies to the two possible
odd classes at $9/2$ if closed, since the neighboring weights
$4,5$ have no opposite-spin doublets under the hypotheses of
[Above four](above-four.md). The proof only needs the longitudinal
derivative. It does not turn the inverse in (8) into a local field
or compute an instanton coefficient.

## 4. If a positive invariant mass threshold is available

A complementary statement needs no charge table or derivative
condition. Suppose
$H^2-|\mathbf P|^2\ge d^2>0$ off the invariant vectors. Work in a
single such sector, or on the mixture if a **common** $d$ holds.
See [Sector (2)](../mass_gap_20261227/gap_sector_dec27.md) for the
former conditional input. On the complement of the invariant
projection $P$ one has $L\ge d^2/(2H)$. Thus
\[
     R=Q^*(aL)^{-1}(1-P),\quad
     \|R\psi\|\le\sqrt{2/a}\,d^{-1}\|H^{1/2}\psi\|,\qquad
     \delta_Q R=1-P .
\]
For **any** operator of parity $b$ acting continuously on the
smooth domain define
\[
             h(B)=R B+(-1)^b P B R .
\]
The graded Leibniz rule gives
$\delta_Q h(B)+h(\delta_Q B)=B-P B P$. Indeed the first term of
$h$ contributes $(1-P)B$, and the second contributes $P B(1-P)$.
For a closed local smear subtract $\widehat z_B$ first. Its
compression then vanishes, and $h(B-\widehat z_B)$ is an actual
primitive. This gives all weights in this larger complex with
an explicit cost in the threshold. The formula does not assume
that $PBP$ itself is a central local observable. If the lower
mass varies by sector, one cannot integrate a uniform estimate
by replacing it by a sector average. Neither the threshold nor
the operator formula justifies a point-supported primitive in the
local field filtration.
