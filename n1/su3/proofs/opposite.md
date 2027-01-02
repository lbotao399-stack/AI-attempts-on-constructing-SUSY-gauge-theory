# Sharp windows for the elementary rows at exactly zero mass

OpenAI Codex, 2027-01-01. A part of D01.2. We use
[the opposite-line test](../../research/overlap_adjoint_20261205/overlap_spectrum_rows_dec25.md)
and [the two stretches](../../research/overlap_adjoint_20261205/overlap_spectrum_paths_dec25.md)
with [variation](variation.md) and [the product bound](smoothing.md).
This is on the actual reference family in joint §1. The
renormalized fields with two extra powers of inverse
length and general auxiliary rows are separate estimates.

## 1. A positive coefficient

Take an ordinary row $\sqrt a f$ of one chirality $\sigma$
in counting units. It may depend on the links. On invertible
fibres put $K=D^{-1}-1$. It is skew Hermitian by
$D+D^*=2D^*D$, changes chirality by the GW identity and
intertwines the paired antiunitary by finite §3. For one
opposite coordinate line $e$ write $P(f,e)$ for the two
signed complete lines of variation §1 including partners
$\bar f J,\bar e J$. This nonnegative number is defined
also on singular fields. On invertible fields
\[
 P(f,e)=p_0\{|fKC^{-1}e^T|^2+|fKC^{-1}(\bar e J)^T|^2\}
\]
where $p_0=\operatorname{Pf}(CD)$. Indeed the centered
skew matrix has only cross blocks. Its upper right block
has rows $(u,v),(-\bar v,\bar u)$ by the spin reality.
The minus from the block Pfaffian cancels the opposite
pair sign. Thus with the original vacuum probability
$\mathbb E_0$ and undivided gauge weight $d\mu$,
\[
 \mathbb E_0\|fK\|^2
       \le \mathcal Z^{-1}\int\sum_{x,e}P(f,e)\,d\mu .               \tag{1}
\]
Sum eight lines per opposite site $x$. The counting metric
uses $C$ unitary. Positivity of the Hermitian form in $f$
gives $|P(f,g;e)|\le\sqrt{P(f,e)P(g,e)}$ on every rank
stratum for its polarization.

At an ordinary two-slot test the singular fibres themselves
vanish by surplus §1, including after a sharp projection of
either row. For an arbitrary disjoint measurable partition
of the singular values with orthogonal projectors $E_j$,
the total variation summed **before** gauge integration
on $\sqrt a f,\sqrt a g$ is bounded by
\[
 \mathcal Z^{-1}\int \sum_j |a p_0 f E_j(1+K)C^{-1}g^T|\,d\mu
 \le a\left(\sqrt{\mathbb E_0\|f\|^2}
          +\sqrt{\mathbb E_0\|fK\|^2}\right)
            \sqrt{\mathbb E_0\|g\|^2}.                              \tag{2}
\]
Use commutation with $K$, orthogonality, then
Cauchy–Schwarz under the vacuum probability. Equations
and noise incidences retain their separate prescriptions.
These inequalities allow phases and partitions chosen
after seeing the links and bounded unit multipliers.
The same argument works with all auxiliary draws included.

## 2. Physical path rows

For unit chiral rows supported at $y,z$ the integrated
absolute polarization at $x$ is bounded by
\[
 A(1+\rho(x,y))^{-\theta}(1+\rho(x,z))^{-\theta},\qquad
 \theta=3-2\cdot10^{-9},
\]
where $\rho$ is the periodic maximum distance in fine
units and $A=e^{C_0V_0} C(1+d+y_N)^C$. To verify this,
bound each diagonal form by its site trace, twice the
sum over eight complete lines since partners interchange.
Sum also the opposite colour. Use the complete-pair
estimate **before** the square root in variation §§2–3
at $s=0$ with two pair marks of unit weight. This costs
$K'_0 C y_N^{2\epsilon} L^{-2\theta l}$ for equal
permitted lengths $l$. Take the largest $l\le N$
allowed by the separation in variation (3), or zero
for close sites. The cap at $N$ and rounding cost at most
$C(1+n_0d+b_{y_N})^{2\theta}$. Apply Cauchy–Schwarz to
the polarized form. Summing the resulting expression over
$x$ costs at most $C A (1+\rho(y,z))^{4-2\theta}$. Within
half the mutual distance of either centre count shells
around that centre and use the other distance for the
second bound. In the remaining region count first within
twice the distance and then in doubling shells of ratio
$2^{4-2\theta}<1$. Start at one for coincident centres.

For the single-root transports to $y,z$ in hybrid §3,
take $D_*=\lceil a^{-1/20}\rceil$. When $\rho(y,z)>100D_*$
use the last $6D_*$ bonds of the longer path, disjoint
from the other by incident §1. Of the stretches $D_*$
to $2D_*$ and $5D_*$ to $6D_*$ steps from that end, one
lies at maximum distance at least $D_*/4$ from $x$.
Indeed coordinate monotonicity and the common lift of
spans at most half the period give mutual distance
$\ge3D_*/4$. Both also miss the two endpoints by at least
$D_*/4$. Expand $P(f_y,f_z;e)$ in the four centered
coordinate letters at $y,z,x,x$. Only one adjoint entry
uses the selected bonds. Smoothing §4 with $m=4$ on that
stretch bounds the **signed** normalized integral by
$C A a^{32}$ after the fixed colour expansion. The
unobserved output at zero uses its unit empty-coordinate
bra. Repeated sites at $x$ need no exception.

For $f=\sum c_y f_y$ at a fixed root with
$\sum|c_y|^2\le1$, the far part of (1) costs
$C A a^{32}(d/a)^8$. For the near part the maximum row
and column sums cost $C A D_*^{8-2\theta}$ by the
preceding shell sum. Use $2|c_y c_z|\le|c_y|^2+|c_z|^2$.
After delaying so that $A\le a^{-1/1000}$ these are
together at most $C a^{-1/8}$. Between distinct roots
of one width the colour sum over $e$ is invariant at
$x$, even if it is a root. The unpaired octet rotation
at a distinct root kills the cross integral. Thus sum
squared cell weights within each width. Cauchy–Schwarz
across the $O(1+\log(d/a))$ widths and boundedly many
extra rules including rays gives
\[
    \mathbb E_0\|f K\|^2\le C_B a^{-1/7}.
\]
The signed estimate on the far part was used only inside
(1), before introducing any exterior spectral choice.

## 3. Local columns and conclusion

For a local row $f$ with site weights $a^2$ as in births
§1, introduce two odd directions for $f,\bar f J$ and
one even direction summed over all signed opposite site
lines. Their full three-label coefficient with its
ordering sign is the right side of (1). The charge on
a subset with $p$ odd and $q$ even marks is
$\sigma(p-2q)$ modulo six. Only $(2,1)$ among nonempty
subsets can be an extracted scalar. Apply hybrid §1 to
the first step. For subsequent steps the per-anchor bound
on each bidegree, including the newly extracted scalar,
is
\[
          Q^{2(p+q)-1} a^{2p} L^{3(p+2q)r/5}
\]
after $r$ steps, $Q=C(1+y_N)^C$. Indeed the single
occurrence costs including child count are $\le L^{3/5}/2$
for odd and $\le L^{6/5}/2$ for even by columns (1).
The exponents add in each product, and $k$ factors
save $k-1$ powers of $Q$, paying the multilinear
estimates of profiles §3 at arities two and three.
Here only derivatives at zero are used. The sum of
new scalar terms costs at most $Q^5 d^4/(L^{8/5}-1)$
since there are $(d/a)^4 L^{-4r}$ anchors. For the
remaining one to three factors at level zero pay
$C(1+V_0)^3 Q^5 a^4 L^{12N/5}$ times the unmarked
price $e^{C_0V_0}$ of vacuum §1 and (5). This bounds
(1) by $A$ with enlarged constants.

Thus for every stipulated elementary ordinary row and
any second row of polynomial counting root mean square
in $1+d+y_N$, (2) is $\le C_B a^{9/10}$ after delay,
also after splitting both chiralities. The same estimate
holds on either side of $c=\delta a$ uniformly in
$\delta\ge0$ for the actual singular values $c$.
On the invertible set the counting norm squared of
$f\mathbf1_{[0,\delta a]}(|D|)$ is at most
$\delta^2 a^2(\|f\|^2+\|fK\|^2)$ by normality and
skew adjointness. These are two-row estimates. They do
not divide individual higher minors by a vanishing vacuum.
