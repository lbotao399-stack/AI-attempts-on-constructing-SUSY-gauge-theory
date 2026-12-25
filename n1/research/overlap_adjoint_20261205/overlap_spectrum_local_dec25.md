# The full singular measure on a local two-form row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2, C14.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [rows (1)–(3)](overlap_spectrum_rows_dec25.md)
through **784bc7545c19a59db19c61aa8963c5fb96d53f72**,
[linear (1)](overlap_division_linear_dec24.md),
blob **46cb5a1bb46922831f48fca12c52cc5c390f9c41**,
and [connected (1)–(3)](overlap_division_connected_dec24.md),
blob **410a60374454c009fc491f795d845805283f7f17**.
Keep the physical lattice, sea, trajectory and real
delay of [continuation §1](overlap_division_continuation_dec25.md).
All the statements below are on the specified cutoffs
at a fixed period, or with the period-dependent
onsets in rows §3.

## 1. A bounded local function in the first integration

Use a chiral row $f$ with restriction at fine site $v$
$$
            f_v=a^2 h_v^T .
$$
Here $h_v$ includes the spin profile and is an adjoint
color column in each spin coordinate. It is a Borel
function of the links of a fixed finite stencil about
$v$, equivariant there, with
$\sup_{v,U}|h_v|\le C(1+x_N)^C$. Allow the function
and the fixed spin coefficients to depend on position
and on the cutoff, with the same size and range bounds.
In particular the columns $Y=F/g$ and
$(YY^T)^{-1/2}Y$ of [the physical tests](overlap_clover_target_dec23.md)
qualify. The latter has operator norm one at full row
rank and is set to zero otherwise. At the former use
the bare $g=2/\sqrt{\beta_{\rm bare}}$ of
[insertions (1)](overlap_division_insertions_dec24.md).
Neither the polar map nor a frame selected from
spatial clovers will require derivatives at rank loss.

The following first-step bound will also be useful
with other raw marks. Use the leftmost raw list of
[sites §2](overlap_division_sites_dec24.md),
blob **7f037e7b00c8360ffa27dfb527c7d95d375278cd**,
with the exterior source order of connected §1.
Allow raw occurrences of $h_v^T X_v$, with $X$
the centered letter in that order, the site bilinears
of sites §1 and bounded gauge singlets on the same
kind of stencil. For a gauge singlet take its
supremum in the same polynomial bound. Use the
per-anchor sum of absolute incoming radii and
numerical coefficients **excluding** the displayed
functions and slots. If its supremum is $D$, the
anchored bound for the output increments and
extracted scalars of order $k\ge1$ in these
occurrences is
$$
                       (Q D)^k,\qquad Q=C(1+x_N)^C .                \tag{1}
$$
Use the support exponent two, or a fixed larger
one allowed in the cited steps. The same estimate
with one $D$ replaced by the sum over all anchors
of one distinguished type, and a factor $k$,
bounds the **sum** over output anchors of terms
having that type. In this sum one may use full
bounds on the remaining occurrences. One can
also take separate input bounds in the multilinear
form of (1) with a fixed increase of $Q$.
These statements refer to the Taylor coefficients
at zero. No smallness condition on a formal
direction is needed to evaluate a fixed degree.

Here are the details for the extra arguments.
Use [November §§11.1, 12.1–2, (12.6)–(12.7)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
and [components §§2–5](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.

1. Keep each actual stencil on the original field.
   On the tree slice its tree links have value one.
   The site rotations cancel by equivariance with
   the letter. Include in the support every possible
   argument and test, on all branches, and the
   root and finite connecting paths. Include also
   the decision stencils for tree, frozen and
   regular inputs, with the enlargements of
   components §3. These additions cost bounded
   cover per occurrence at fixed $L$ and stencil.
   The location of the support does not depend on
   which individual argument has nonzero value.
   The usual estimates for open ends and sends
   apply on the third list, after expanding its
   finite spin and color choices. Distinct slots
   in a nonzero term of that list remain distinct.
2. While the intact sector still has its broad
   charts, multiply the occurrence by the product
   of $\chi_{{\rm hard},e}$ on **every** possible
   regular non-tree argument. It is identically
   one on the chart supports. In the subset
   expansion keep these protectors on the selected
   occurrence even if other profiles have been
   deleted. Include the arguments in the Gaussian
   component before using factorization. At a
   seeded or frozen region use the corresponding
   actual input and prescribed assignment. There
   is no assertion that the new occurrence
   forces a seed.
3. For a regular output component take the union
   of the above regular non-tree arguments with
   the held set of (12.6). Add the common wider
   holding profile there, equal to one on a
   neighborhood of the protector supports. For
   the change from $z_e$ to $U_e$ use
   $a_e=\log(U_e\bar V_e^{-1})$,
   $z_e=(a_e-\bar a_e)/g_{\rm step}$,
   $g_{\rm step}=x_N^{-1/2}$, with the comparison
   background and displacement of components §2.
   The density in these coordinates is the
   normalized marginal density at $z$ times
   $g_{\rm step}^{-\dim J}\prod_{e\in J}j(a_e)^{-1}$
   for the held set $J$, counting Lie dimensions
   in $\dim J$. Here $j$ is the Haar density
   of the chart. The Borel arguments are now
   constant, including at changes of rank.
   Frozen inputs were already fixed. If a smooth
   factor shares a held argument use the same
   variables throughout that component. The
   remaining explicit coarse calls are smooth
   on their own good domains. Return to $z$
   at the evaluation point **with** the Jacobian,
   leaving just the differentiated density
   divided by the undifferentiated one in the
   integrand, together with the derivatives of
   the smooth factors.
4. In orders through six the score in (12.7)
   costs at most
   $C_L(1+b_N+S_{x_N}+\mathrm{size})^C(1+|z|)^{12}$,
   where size includes all added supports.
   The uniform marginal and inverse bounds of
   Lemma 10.6 apply to this enlarged coordinate
   list. Its length is at most
   $C_L(1+b_N)^4\mathrm{size}$, counting the
   occurrence costs in size. Thus Gaussian
   moments with the reserved decay of components
   §4 and the spare cover and kernel exponents
   pay this polynomial. Differentiating a smooth
   protector gives the same bound after increasing
   the fixed power. The domination argument
   following (12.7) applies on a neighborhood of
   each evaluation point with compact held charts.
   In particular it uses only the uniform value
   bounds on the Borel functions. For an assigned
   exceptional output use its value test directly.
5. The remaining hit, rooting and restoration
   estimates are those of [local §2](overlap_division_local_dec24.md)
   and connected §3. Each added stencil has bounded
   multiplicity of possible roots for a given fine
   input bond. A fixed enlargement at the current
   cover radius costs at most a fixed polynomial
   in $1+b_N$ per hit. Keep the sector decisions
   determining these arguments in the same
   components, so that disjoint enlarged supports
   still give disjoint calls and zero Gaussian
   cross blocks. Use the small-activity estimate
   on the added occurrences after rescaling to
   per-anchor size $1/Q$, choosing $Q$ large
   enough for all their value, slot, chart,
   tree and cover costs. The unmarked factors
   keep their original small bounds. This gives
   (1) by homogeneity, allowing independent
   label choices in the majorant. In the total
   sum root the tree at the prescribed occurrence
   as in local (2), with at most $k$ choices.
   The edge sums use hits for all its children.
   Positions of an output anchor are then
   determined by the prescribed rooting rule.
   This accounts for the change from a supremum
   to a sum. For several input directions use
   the ordered expansion or the polarization
   bound $k^k/k!\le e^k$. Increase $Q$ once.

Only this first step uses the rough estimate
(1). All remaining steps use linear (1)
and connected (2)–(3) on the resulting arrays,
with the unmarked fits unchanged. For a total
sum with one distinguished input the same
rooting proof applies there with a scale
polynomial per nonlinear occurrence. For a
single input summed over all anchors the
linear bound is $C L^{-w}$ before the summation,
since the sum now already includes all children.

## 2. Three marked directions

Use two odd directions $fX,\bar f J_{\rm spin}X$
and one even direction
$$
      \sum_{\substack{x\\\mathrm{fine\ sites}}}
        F_{x,-\sigma},
$$
where the last summand is the signed centered
site **bilinear** in sites §1, of opposite
chirality to $f$. Give each of the three
directions its own square-zero variable.
The coefficient of their product, with the
source permutation and the sign $\sigma$ of
the first pair restored, is the whole right
side of [rows (1)](overlap_spectrum_rows_dec25.md)
before normalization. The color sum is essential
here. The test is invariant before any gauge
integration and has a definite value on all
kernel strata.

After $r$ integrations from the fine level
let $p$ count the odd directions and $q$
the even direction in a coefficient. Thus
$0\le p\le2$, $0\le q\le1$. Its parity is
$p$ modulo two, and its charge is
$\sigma(p-2q)$ modulo four, with the common
choice of sign of the odd charge. Among
nonempty subsets only $(p,q)=(2,1)$ can
give an extracted scalar. Write $D_{p,q}(r)$
for the per-anchor supremum as in connected
(1) of the increments, plus the analogous
norm of the scalar **newly** extracted on
that step. Sum over the subsets of that
bidegree. At unchanged unit radii one has,
for $1\le r\le N$ and $p+q>0$,
$$
   D_{p,q}(r)\le Q_1^{2(p+q)-1}a^{2p}
                              L^{(3/5)(p+2q)r},\qquad
                    Q_1=C(1+x_N)^C .                              \tag{2}
$$
Indeed (1) proves this at $r=1$. In a further
linear step the odd bound including the parent
count is $C L^{1/2}$, the even one $C L$.
Use $C L^{1/2}\le L^{3/5}/2$ and
$C L\le L^{6/5}/2$ with the fixed large $L$
of the induction. Equivalently the choices
in [inverse §1](overlap_division_inverse_dec24.md)
and [sites §3](overlap_division_sites_dec24.md)
can include these fixed leading constants
before fixing $L$. An even nonempty subset
has $p+2q\ge2$. This pays the linear part
with half the right side. For a nonlinear
term with $k=2$ or $3$ inputs, their exponents
of $L$ and $a$ add, while the powers of $Q_1$
add to $2(p+q)-k$. Increase $Q_1$ to absorb
the fixed subset counts and the factors
$p_s^{k-1}$ in connected (3) for every level
$s$. Those polynomials are bounded by one
fixed power of $1+x_N$. This pays the second
half. The formal evaluation at degree three
uses the multilinear bounds at zero, even if
a first derivative in the even direction
is large. The previously extracted scalar
is kept outside this recurrence.

There are $n^4 L^{-4r}$ anchors after step $r$,
$n=d/a$. The sum of scalar costs at all steps
is at most
$$
   Q_1^5 n^4 a^4
          \sum_{\substack{1\le r\le N\\\mathrm{steps}}}
                          L^{-(4-12/5)r}
                  \le \frac{Q_1^5 d^4}{L^{8/5}-1}.                \tag{3}
$$
The remaining marked terms at level zero come
from at most three increments with disjoint
nonempty label sets. Use the exponential and
packing bound of [first boxes (1)](overlap_division_small_dec24.md)
and [the vacuum lower bound (2)](overlap_division_target_dec24.md).
In the product of their norms use (2) at
$r=N$ and sum each over at most $V_0$ roots.
Apart from $e^{C_0 V_0}$ the added cost is at most
$$
       C(1+V_0)^3 Q_1^5 a^4 L^{12N/5}.
$$
In fact a partition into $k$ pieces contributes
$Q_1^{6-k}$, and the unmarked terms in the
packing can be summed independently in the
majorant. The scalar (3) can only multiply
an unmarked term. These estimates keep the
compensation of the unmarked trajectory on
both numerator and denominator.

It follows by rows (1) that
$$
 \boxed{\displaystyle
    \mathbb E_0\|fK\|^2\le
        \frac1{\mathcal Z}\int
           \sum_{\substack{x,e\\\mathrm{sites,\ opposite\ lines}}}
                           P(f,e)\,d\mu
         \le e^{C_0 V_0} C(1+d+x_N)^C .}                           \tag{4}
$$
In particular the sum over the other coordinate
line has incurred no inverse spacing power.
The estimate of a signed third coefficient
was used only on a sum already proved
nonnegative at every configuration.

## 3. Consequences for individual spectral cuts

The deterministic bound on $\|f\|$ is
$C d^2(1+x_N)^C$. For any second row with
this bound in root mean square, rows (3)
therefore bounds the absolute variation
for $a^{1/2}f$ against that ordinary row
with its $a^{1/2}$ by
$$
              a\, e^{C_0 V_0} C(1+d+x_N)^C
                              \le C a^{9/10}.                     \tag{5}
$$
The last bound uses the period-dependent
delays of rows §3 with the increased constants.
It holds for every disjoint partition,
with arbitrary spectators bounded by one
in modulus. In particular it includes the
joint local, path and measured fine rows of
[paths §3](overlap_spectrum_paths_dec25.md).
Splitting both chiralities costs only a fixed
constant. On invertible fields
$D^{-1}(D^{-1})^\dagger=1+KK^\dagger$. Hence
for the same $f$ and every $\delta\ge0$,
$$
   \mathbb E_0\| f\,\mathbf1_{[0,\delta a]}(|D|)\|^2
         \le \delta^2 a^2 e^{C_0 V_0} C(1+d+x_N)^C .                \tag{6}
$$
In (6) one integrates with $p_0$, whereas
(4) uses undivided saturated coefficients
also at $p_0=0$. The elementary result
(5) does not rescale to the renormalized
physical current by multiplying it by
two extra inverse powers.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
