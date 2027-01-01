# The November integration step with complex gauge coupling and occupied coefficients

**31 December 2026 dependency erratum.** The use of the occupied Integrand/Curvature common-pair estimate in Section 1 requires the relative-tree-frame correction described in the [source audit](../actual_raw_repaired_common_frame_audit_20261231/README.md). This correction preserves the physical raw column and law but changes the auxiliary comparison on the failed-repair regions; the subsequent signed connected activities and fitted-source estimates must be re-registered on that corrected reference. The original derivation below records its historical input; do not treat the dependent estimates as independently exempt from this audit.

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C16 and C17.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Input **ae488a8fc812ecec4a2e87af6e2953581db3f38d**.

This is the input check requested in [the separate reading §2, items 1 and 3](overlap_separate_reading_dec25.md).
I use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
*Continuum Yang–Mills Theory*, PDF SHA-256
`1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24`.
Numbers without links to the packet are those of that text.
The conclusions below are relative to the real Wilson estimates specified here
and to the occupied matrix estimates cited below. They give the changes of
hypothesis in the integration, including single insertions.
No SU(5) projection, matter multiplicity or chiral theorem is imported.

## 1. Statement of the step

Keep the geometry and block kernel of [stationary §1](overlap_occupied_stationary_dec24.md).
The noise stiffness lies in the fixed positive band, the smoothing history is
the fixed one of Theorems 8.1 and 9.1. The group is $SU(2)$ in its faithful
two-dimensional representation with price $s(U)=1-\operatorname{Tr}(U)/2$.
The links are periodic. The spinor lives at the gauge sites. Use the same real
flat spin signs on both levels, with every lifted path carrying its own sign.
For four antiperiodic directions this is $(-1)^{w_1+w_2+w_3+w_4}$ for winding
numbers $w_i$. The odd block factor $L$ is a power of three. Every side
contains the comparison rectangles, including all the short enlargements.

At input level $y$ and output level $x$ set, as in
[components §1](overlap_occupied_components_dec24.md),
$$
 y=x+\frac{11}{3\pi^2}\log L,\quad
 g=y^{-1/2},\quad S_y=\exp((\log\log y)^2),\quad
 t=\tau(y)=gS_y,\quad t'=\tau(x),\quad b(x)=\lceil(\log x)^2\rceil .
$$
Use $r=b(x)=b$ and $M_f=b(y)$ in §§10–13. Take the finite list of output
exponents, including later reserve increases, then $L$ sufficiently large,
then the slot weight $h$ sufficiently large, then $x$ sufficiently large.
The side threshold is as in components §1. A factor $p$ below is bounded by
$C_{L,h}(1+b+S_y)^C$ with a fixed power that can increase a finite number
of times. For every fixed $j>0$,
$$
  g^j p\to0,\qquad
  g^{-j}p(e^{-c_L b}+e^{-c_L S_y^2})\to0,\qquad
  (1+b)^j/S_y\to0 .
$$
In the last limit the numerator may contain any fixed power of $1+b$,
but no arbitrary power of $S_y$.

Use the exact integrand of [integrand §§1–3](overlap_occupied_integrand_dec24.md)
including the tags, real repairs, comparison matrices, test stencils,
unscaled compensation and all flag predicates. The following changes to
Part I are allowed together.

* The inverse coupling obeys $y/2\le\operatorname{Re}\beta\le2y$,
  $|\operatorname{Im}\beta|\le3y/(1+\log y)^{30}$. The trial wave in the
  occupied column obeys $|z|\le g$. All chart tests, link arguments of hard
  predicates and thresholds stay real.
* In the **positive** exponent take regular $E$ of anchored norm at most
  $\eta\le16g t'$. In the packing take $K$ of hit norm at most $16g t'$.
  Both are even exterior arrays with creator count minus removal count
  zero modulo four, invariant including their slots, with the branch and
  support rules of [startup §1](overlap_occupied_startup_dec24.md).
  In (119.5) use the connected $b(y)$-ball cover, weight $h$ per slot and
  the second moment of the farthest slot about the anchor. Use the maximum
  through six left derivatives in directions of size $t(1+d(o,e))^2$
  at the initial site of each link $e$ about anchor $o$ on the regular germ.
  For $K$ only **values** on the prescribed branch are required, with
  all the predicates and the sum over assignments retained. In particular
  the input assertion here is weaker in differentiability than (119.5).
  The regular sum fixes an anchor, the exceptional sum a hit anywhere.
  Output uses $b,t'$ and any of the prescribed cover exponents.
* Use the kernel and simultaneous comparison bounds of
  [curvature §4](overlap_occupied_curvature_dec24.md),
  [integrand §2](overlap_occupied_integrand_dec24.md) and
  [regions §§1–4](overlap_occupied_regions_dec24.md), including the true
  lengths and common order of comparisons. The unscaled local occupied
  scalar and graph have the flat subtractions and jets of
  [mixed](overlap_occupied_mixed_dec24.md) and components §3.
  Scalar gauges and their row selections are exactly §§7–11 with the
  actual shared samples. No estimate for arbitrary independently chosen
  rows, unrelated clipped graphs or an unconstrained exceptional activity
  is asserted.

**Conclusions.** With the reference scalar of §2 below and the flat occupied
logarithm removed, before the stationary jet and kinetic adjustments, the step
has the disjoint flag representation of startup §1. The regular logarithm
above the comparison base has absolute hit at most $pg$ including six
derivatives. The exceptional hit in value is at most
$C_L e^{-c_L S_y^2}$. At zero wave the part involving $E$, other than
one linear principal occurrence alone at both connected sums, has absolute
hit at most $pg\eta$. At $z=0,E=0$ the absolute hit beyond the two local
cumulants of §4 below is at most $pg^3$. These are uniform in the period
and initial cutoff. With fixed tests the maps are holomorphic on the
interiors along admissible holomorphic input lines.

For the **sharper** §13 conclusion require also the short scalar and
summed two-leg jet hypotheses in §5 below. At $z=0$ the difference of
regular logarithms obtained by turning on $E$ with $K$ fixed has a
representation of anchored norm at most
$(C_A/L+\varepsilon_{L,h}(x))\eta$ at each requested exponent $A$,
with $C_A$ fixed before $L,h$ and $\varepsilon_{L,h}(x)\to0$ at fixed
$L,h$. The flag estimate survives the necessary mask changes.
Section 6 gives the separate initial step, §7 the one-odd-source version.
## 2. The real sector and its exact complex density

Take the same tree slice, row, noise and fine selectors, seed list and frozen
links as §§10.1–10.4. In this section $L$ in $La+f$ is the affine row map
of (11.2). Use its projected Gram precision $A$ with identity completion,
source $j$, window covariance $C$ and mean $\bar a$ of (10.18)–(10.19).
The symbol $E$ **inside a matrix formula in this section** is $AC-I$.
It is unrelated to the incoming exterior coefficients. The real inputs
to the proof are the following.

1. Require the three local tests of Lemma 10.3 on each required neighborhood.
   Predictors and rows use one field pair and the same samples. Inspected
   output flags agree with the actual ones. Listed fine and noise seeds
   obey the lower bounds $\delta_{\rm fine} t,W_0t$, unlisted candidates
   the upper bounds $2\delta_{\rm fine}t,2W_0t$. The energy before multiplication
   by the inverse coupling is at least $c_L t^2$ per seed with the annulus
   error of Corollary 10.4. The geometric hypotheses also apply on the
   differentiated partition supports.
2. Lemmas 10.5–10.6 give uniform positive lower and upper spectral bounds
   at fixed $L$ on $A,C$ and their principal compressions, exponential rows
   and columns, the positive derivative factors $C_Lt$ with the weights
   of (10.17),(10.20), and exponentially small $E,E_u,A\bar a+j$
   (the last with an additional $t$). The window compressions retain
   every crossing Gram row. In particular, for an index set $I$ the
   marginal precision on it uses $C[I,I]^{-1}$.
3. Lemma 10.8 gives the remote prediction bounds including (10.30) on
   the guarded lists. Use its strict smaller plateau for derivatives.
   The argument is deterministic at fixed $Z$. The sizes are $t,t'$
   and the multiplier in $a=\bar a+gZ$ is the real $g$. In these three
   inputs nothing has been complexified. The relative scale requirements
   follow from $t'/t\le2$, $b\le M_f\le2b$, $b/\log(2/t)\to\infty$
   and §1's delays.

Use the branch of the logarithm real on the positive axis. With
$s_\beta=(2\pi/\beta)^{\dim G/2}j(0)$, where $j(0)$ is the Haar density
at the origin, the scalar (11.3) becomes
$$
 e^{v|\Lambda|} Z_{\beta\kappa}^{-|E'|}
     s_\beta^{N_{\rm nt}}(\det A^\flat)^{-1/2}.                      \tag{1}
$$
Here $v$ is the scalar of the incoming density, $Z_{\beta\kappa}$ the
bond normalizer at noise stiffness $\kappa$, $|E'|$ the number of output
bonds, $N_{\rm nt}$ the number of non-tree input bonds and $A^\flat$
the no-hole identity-link matrix with the same tree. The change of
tree slice at flat field is the root-fixed gradient of §11.1, of absolute
Jacobian one by eliminating the tree edges. The flat Gram rows kill the
gradient, so (1) is independent of that choice. For
$a_0=\operatorname{Re}\beta$, the real bond integral is at least
$c_L a_0^{-3/2}$ by the identity ball, and its integral with one price
inserted is at most $C_L a_0^{-5/2}$ by quadratic growth there and
strict positivity outside. Hence
$$
 \left|Z_{\beta\kappa}/Z_{a_0\kappa}-1\right|
 \le |\operatorname{Im}\beta|\kappa\,
       \mathbb E_{a_0\kappa}s(U)\le C_L|\operatorname{Im}\beta|/a_0<1/2 .
$$
Extract the whole factor (1). In particular there is no modulus estimate
raised to the number of bonds in the component calculation.

With $a=\bar a+gZ$ the normalized Gaussian on the same real variables
has covariance $yC/\beta$. Indeed expanding the square and dividing by
its density leaves, in the exponent,
$$
 \begin{aligned}
 &-\tfrac{\beta}{2}\|L\bar a+f\|^2
  -\beta g(A\bar a+j)^tZ+\tfrac{\beta}{2y}Z^t(C^{-1}-A)Z\\
 &\qquad -|F|\log s_\beta
       -\tfrac12(\log\det A-\log\det A^\flat)
       +\tfrac12\operatorname{Tr}\log(I+E),                         \tag{2}
 \end{aligned}
$$
besides the protected Haar ratios and other rows.
Here $|F|$ is the number of frozen non-tree links. The last line follows
from $\det C=(\det A)^{-1}\det(I+E)$ and the missing Gaussian factors on
$F$. The sign of the frozen deficit matters. The matrix products in
(10.24) keep the orders
$$
 (A+uI)^{-1}=\widetilde R_u\sum_{n\ge0}(-E_u)^n,\qquad
 C^{-1}-A=\sum_{n\ge1}(-E)^n A .
$$
The sums are the convergent inverse series. In the integral for $\log A$
the inverse has a minus sign. Pair its window diagonal with that of
$A^\flat$ at the same tag. Proposition 10.7 continues to give the
determinant tails and (10.25) for the ordered lists, since only the
ratio exponents acquire the factor $\beta/y$ of modulus at most three.

Integrate unused coordinates first. The Gaussian marginal on $d$ real
coordinates indexed by $I$ has covariance $yC[I,I]/\beta$ by completing
the square on the positive axis and analytic continuation on the right
half-plane. A zero cross block gives independence in the sense of product
densities. Relative to the real law with covariance $y C[I,I]/a_0$ the
absolute density has the *constant* multiplier
$$
 (|\beta|/a_0)^{d/2}
 =\exp\left\{\tfrac d4\log(1+(\operatorname{Im}\beta/a_0)^2)\right\}
 \le\exp\{9d/(1+\log y)^{60}\}.                                    \tag{3}
$$
By §12.1 an enlarged support of total cover size $m$ costs at most
$C_L(1+b)^4m$ coordinates. The exponent in (3) divided by $m$ tends to
zero. It consumes an arbitrarily small fixed cover reserve and tends
to zero itself on bounded covers. This is why a complex Gaussian on
the real slice suffices even when the number of lattice sites is unbounded.
## 3. Integrated estimate on one selection

Use the exact first gas of Lemma 11.1 in the following order. Select
disjoint incoming $K$ with their exact assigned flags, off-union tests
and incidence to nondefault plaquettes. Take complete seed components
under the $500r$ rule, keeping the compulsory products with their
$200r,300r,304r$ requirements. Keep unselected choices untested unless
a specified query needs their answer. On the incoming regular exponential
use the power series with its factorial. Split each remote occurrence
linearly into its $\chi_{\rm int}$ part and raw minus that part, with all
hard protectors, as in (11.6). Require the $600r$ test on the full lists,
including the halos of the indicators and retained kernel arguments.
Nonremote terms are incident to a compulsory product. Unknown exterior
values are never assigned a small-field estimate.

Use the support list of [integrand §3](overlap_occupied_integrand_dec24.md)
including absent choices, likelihoods, repair priorities, site frames,
every send, coincident letter, path, covariance and window. Conditional
Haar frames change by right multiplication under the root-fixed gauge,
so their probability law is unchanged. A decision changed by another
selected support forces an intersection at a retained query. Conversely
disjoint compatible supports reconstruct these decisions, use disjoint
frozen links and independent instruction restrictions, and have zero
Gaussian cross blocks. Thus integrating each component gives exactly
(11.9) in the even exterior algebra. Apply the common occupied vector
once after multiplying the outputs. The matching operation itself
must precede this factorization. The final external one-plaquette
read is used only for the output flag predicate of §11.2.

**Seed bound.** The real part of the first square in (2) is nonpositive.
For $m$ typed seeds the energy and annulus inputs of §2 give an exponent
bounded above by
$$
 -c_L a_0 t^2 m+
 C_L b^6\{|\beta|t^3+t e^{-c_L b}\}m+
 C_L(1+b)^4(1+\log y)m .
$$
The last term includes the inverse $|s_\beta|$ factors, local window
diagonals and tag likelihoods of (11.5). This estimate is on the
prerequisites of each whole product. Failure makes that product zero.
Differentiation at fixed hard links preserves the threshold intervals
and permits the fixed powers of $g^{-1}$ and support polynomials of
(12.8). The supported comparison words cost at most
$\exp(C_L h^2\sum_j|S_j|)$ by regions (3), with the sum over the
actual changed regions. The number of their sites, failed short
roots, halo and placement costs, counted with multiplicity, are
bounded in the exponent by $C_{L,h}(1+b)^C m$ by regions §4 and
components §3. The shared relative order has one probability law.
Every failed short root is assigned once. Summing its exponential
with its factorial thus costs at most this same type of exponential.
Since $a_0t^2\ge S_y^2/2$, the resulting hit for a connected seed
product after all such charges has the gain $e^{-c'_L S_y^2m}$.
No estimate of the absolute value of $K$ divided by a seed probability
is used.

**Ratio and tail bounds.** Let $b_\gamma$ be the enlarged envelopes
of (10.25) and $P_\gamma$ one plus the sum of squared Gaussian norms
at the one or two endpoints, counting both when equal. Set
$x_\gamma=\sqrt{b_\gamma}$. For the selected ordered ratio terms
$\phi_\gamma$ we have
$$
 |e^{\phi_\gamma}-1|
 \le b_\gamma P_\gamma e^{b_\gamma P_\gamma}
 \le x_\gamma e^{2x_\gamma P_\gamma}.
$$
The quadratic part of $\sum_\gamma x_\gamma P_\gamma$ has diagonal
matrix $M$ of norm arbitrarily small by (10.25), since an ordered
ratio is selected at most once. Denote by $C_I$ the **real comparison**
covariance $yC[I,I]/a_0$ here. Then
$$
 \mathbb E\exp(8Z^t M Z)=
 \det(I-16 C_I^{1/2} M C_I^{1/2})^{-1/2}
 \le\exp(C_L\textstyle\sum_\gamma x_\gamma).
$$
Indeed each eigenvalue subtracted from one is at most $1/2$ and
$-\log(1-u)\le2u$ there. Thus the joint fourth norm is at most
$\prod_\gamma C_L x_\gamma$. The fixed derivatives of the exponents
at fixed $Z$ satisfy the same envelopes. Polynomial factors in
$x_\gamma P_\gamma$ can be absorbed by a fixed increase of the
exponential and smaller threshold. This is one tilt even with many
coincident endpoints.

For a companion telescope over its actual guard list as in §11.1.
Every nonzero term, including derivatives, needs a representative
$|Z_i|\ge c_L S_y$. Group coincident physical representatives and
retain all their input weights. For $q$ distinct ones the exponential
moment of their sum of squares at a sufficiently small positive
argument is at most $C_L^q$ by the same determinant formula and
the uniform covariance bound. The probability is at most
$C_L^q e^{-c_L S_y^2 q}$. Count the bounded background multiplicities
of §12.1 once per physical representative. For an inherited companion
its choices of representative are bounded by the size of its full
protected list. There is no tail gain per repeated event.

**Derivatives.** For regular output take $J_\Gamma$ in (12.6) to include
all possible hard fine arguments, also of the repaired links, projections,
$K$ and test halos. All are chart protected. Insert the additional
compact hold profile of §12.1. If $\bar V$ is the copied output field,
on each such link the real substitution is
$$
 a_e=\log(U_e\bar V_e^{-1}),\qquad z_e=(a_e-\bar a_e)/g .
$$
The new density relative to Haar on the held variables and Lebesgue
elsewhere is $g^{-\dim J_\Gamma}\prod_{e\in J_\Gamma}j(a_e)^{-1}$
times the normalized complex marginal. The logarithmic differential
of its Gaussian factor is
$$
 -\tfrac12\operatorname{Tr}(C[I,I]^{-1}\,d C[I,I])
 -\frac{\beta}{2y}\,d(Z^t C[I,I]^{-1} Z).                           \tag{4}
$$
The held velocities cost at most $C_L S_y(1+b+\mathrm{size}(\Gamma))^C$
by (10.20) and the copied-link bounds. The Haar factors have bounded
inverse on the protectors. Use (4), inverse differentiation and
$\dim I\le C_L(1+b)^4\mathrm{size}(\Gamma)$ in the derivative of the
density divided by the density. Up to six derivatives its absolute
value is bounded by
$C_L(1+b+S_y+\mathrm{size}(\Gamma))^C(1+|Z|)^{12}$.
Here the size is the sum of covers plus seed charges of §12.1.
Only hard **fine** arguments are held. Any remaining explicit output
dependence must be on the smooth good branch. Each unheld variation of
an incoming germ is a whole direction in its norm. No derivative of a
jump or of an incoming exceptional coefficient is taken.
After differentiation return to the original variables. Compact
containment and the spare relative form bound in (10.25) dominate
the difference quotients locally by integrable Gaussian polynomials.

Apply Hölder with exponents $4,4,2$ to the joint ratio, the intersection
of distinct tail events and the remaining Gaussian polynomials. Use
suprema for the ordinary bounded factors and the seed bound above.
Multiply by (3) once for this marginal. This proves the bound (12.9)
with one overall polynomial in the size and the scales, the product of
ordinary weights, $C_L\sqrt{b_\gamma}$ per ratio and the reduced seed
and distinct-tail gains. Flagged output uses the same bound in value.
Integrating the remaining frozen links and tags costs one.
## 4. The two logarithmic orders and the exclusion correction

For an incoming coefficient of cover $n$, degree $d$ and total new
path length $D$, (11.7) and regions (4) give enlarged cover
$$
                 C(1+n/L)+C d+C D/b.                               \tag{5}
$$
The geometric constants are chosen before $L$. Each segment of $b$
steps with its fixed stencil fits a bounded number of balls, including
the starting segment at each slot. First choose $L$ so that the sum
of all required exponent charges on $C n/L$ is less than $n/2$.
Delay the coupling so the charge on $C D/b$ fits the length reserve.
The factor per slot is a fixed constant for this list of exponents.

To see that there is no pairing factorial, use the two ordered lists
of regions §2. In the incoming exterior product discard repeated
signed letters. In the comparison product reduce repeated canonical
letters first, retaining the original supports with the contraction
contacts. After reduction each list has distinct signed labels.
Order their disjoint union. A pairing sends the lesser label to
the larger, specifying the exact list, coordinate, type, spin and
color of the target. The latter accepts once. Open slots retain the
output coordinate. Every valid encoding recovers one matching.
With the two-sided contraction sum $b_L\ge1$ and open sum
$s_L\le C L^{-3/2}$ of regions §2, assign costs $b_L/(u h^2)$ for
sending, $u$ for accepting and $s_L$ for opening, relative to the
slot weights. The arbitrary powers of $u$ cancel. Taking
$u=\sqrt{b_L}/h$ gives $s_L+2\sqrt{b_L}/h$. Choose $h$ after $L$
so that even with (5) the resulting factor is at most
$C_A L^{-3/2}<1/2$. The comparison reduction costs were included
at the seeds in §3. Only finitely many differentiated slots lose an
end estimate. Their fixed-$L,h$ costs, powers of $1+d$, direction
transfers, representative and position counts are paid by the spare
degree, length and cover gains times one scale polynomial.
For an anchor at distance $l$ along an attached path use the
remaining $e^{-c_L l}$ and sum over the shortest representatives.
For a hit on an enlargement count the anchors in its diameter.
Thus at a fixed hit the incoming costs are at most $p\eta,p\|K\|$
before the gains for any required seeds.

For the remaining elementary activities use the gauge table on
pp. 149–151, with $\beta g^2$ bounded. Local Haar and smooth nonlinear
Taylor losses and short classical rows obey the same absolute
estimates there. In particular a degree $j$ with one power of
$\beta$ costs at most $p g^{j-2}$, an unscaled degree $j$ costs
$p g^j$. The ratio, tail and mismatch terms have the extra gains
above or the cut gain $e^{-c_L b}$. For the occupied terms subtract
flat values on the cover before cutting. The free open graph sums
to zero for each lifted displacement, so the same transport for
each displacement leaves the identity unchanged. On short good
arguments the common axial logarithms are bounded by
$C_L(1+b)^C t$. Use the protected radial extensions of components §3,
where the clipping is inactive, and its differentiated path bounds.
A vanishing order $j=1,2,3$ after the cut retains $p g^j$ through
six derivatives. Each derivative removing a Taylor factor brings a
normalized argument variation, and a cutoff derivative uses the
same width as the argument bound. Long terms cost $p e^{-c_L b}$.
The wave difference costs $p|z|$ by the fixed analytic column disk.
This proves an elementary hit $pg$ after the necessary reserves.
No Part I cap smaller than the individual bounds in §1 has entered.

With a spare cover unit let $R$ be the resulting hit. A parent of
cover $n$ can place a child at at most $(2b+1)^4n$ sites.
For $j$ children, $n^j e^{-n}\le j!$. In the exponential series
the choice of a root changes the divisor for $k+1$ vertices to
$1/k!$. The remaining ordering of children pays the factorial at
each vertex. The number of plane rooted trees with $k$ edges is at
most $4^k$, so the sum for a prescribed hit is bounded by
$$
                 R\sum_{k\ge0}(4(2b+1)^4 R)^k .                   \tag{6}
$$
Distinct-label restrictions decrease the absolute bound. For the
separate exponential lists the multinomial coefficient gives the
same normalization. Apply (6) to the integrated selections. The
polynomial in their total size in §3 is absorbed by the previous
reserve, with one scale polynomial remaining. Hence the new hit
still obeys $pg$. Apply (6) again to the logarithm (12.14).
For this use group connected overlap graphs by their breadth-first
tree rooted at the first label, with least-index parent in the
preceding layer. The extra edges inside a layer or to a permissible
later parent form a Boolean interval. The alternating sum on that
interval has modulus at most one. This proves the tree bound for
the logarithm in the commutative even algebra.

For fixed flagged supports the restricted logarithm lacks exactly
the clusters meeting their union. Restore the unrestricted exponential
and expand the negative of those missing terms in another exponential.
Merge intersections retaining the original disjointness, assignment
and coverage tests. An omitted cluster meeting several flags occurs
once. Each resulting component has an original flag, hence a seed.
Use (6) here with the flag weights first increased by
$e^{c'_L S_y^2}$ for a sufficiently small positive rate and undo
that factor at least once. The resulting hit is $C_L e^{-c_L S_y^2}$.
The same proof applies to a mask increase from $X$ to $Y$ by keeping
$(\mathbf1_{G_X}-\mathbf1_{G_Y})F$ on its old domain. A nonzero
difference sees a flag in $Y$. Nonnested changes pass through the
union. The enlarged hit of these correction terms must still meet
(6) before using the flag gain. This uses the quantitative estimates
of [inherited §§3–4](overlap_occupied_inherited_dec24.md).
The finite identities pass to absolutely convergent sums, also with
a common activity multiplier of modulus two after delay.
This gives the logarithm identity by continuation from zero and
holomorphy by local uniform domination, at fixed tests.

For the nonprincipal $E$ terms use (13.3). If $\eta>0$ multiply
each $E$ majorant by $\epsilon_*/\eta$ and each other small majorant
by $\epsilon_*/g$, with $\epsilon_*=c[C_{L,h}(1+b+S_y)]^{-M}$.
Choose $M$ large for the finitely many tree thresholds. An ineligible
occurrence meets a seed, a companion meets a tail or seed, and a
repetition costs a second $E$. Undoing two gains gives
$p(\eta^2+g\eta)\le p g\eta$. For $\eta=0$ the difference vanishes.

Finally put $E=0,z=0$. Use (14.1) with the occupied Taylor grades
above and charge grade three once to a component with a seed, tail
event, long term or other cut exception. The gain beats $g^j$ for
each fixed $j$. The majorants thus converge on the auxiliary grade
disk of radius $\epsilon_*/g$. At orders one and two expansion of
the positive logarithm gives, for the signed exponent contributions
$T_{j,\gamma}$ of grade $j$,
$$
 \sum_{\substack{\gamma\\\mathrm{short\ labels}}}
      \mathbb E(T_{1,\gamma}+T_{2,\gamma})
 +\tfrac12
 \sum_{\substack{\gamma,\gamma'\\\mathrm{ordered\ short\ pairs}}}
 \big(\mathbb E(T_{1,\gamma}T_{1,\gamma'})
          -\mathbb ET_{1,\gamma}\,\mathbb ET_{1,\gamma'}\big).       \tag{7}
$$
Keep the singleton or union good indicators, shared tree tags,
and actual no-hole marginals, including coincident indices.
Disjoint pairs cancel. Every $K$ requires a seed and is absent
from (7). Cauchy's integral bound on the remaining series gives
$p g^3$. This proves the first conclusions of §1.
## 5. The principal term in §13

On each incoming patch of cover $n$ with $n^3<L$, require zero
scalar value and zero scalar Hessian on affine pairs at the identity.
Require signed translation invariance of the sum of short two-leg
kernels there. In the lifted displacement symbol with the incoming
free projections require zero value and first derivatives at zero
as in [cancellation §1](overlap_occupied_cancellation_dec24.md).
At ties split equally among the centered lifts with their own spin
signs, as in the text following (119.5). The symbol is continued from
the lifted coefficients. The zero of the argument is a jet test.

The sole surviving term after §4 is (13.4) with the actual decorated
integrand of inherited (2). Its sign is positive, since the incoming
regular exponent and the resulting logarithm use that convention.
Integrate with the no-hole tree law and (3) on the complete list.
No other occupied change occurs. Let $d$ count incoming letters.
The twice-weighted open end sums in inherited §2 cost $C L^{-3/2}$
per end. Increase $h$ so $b_L/h^2\le L^{-5}$. The leading
unvaried cost per original anchor including support weights is
$$
 C_A e^{C A n/L}(C_A L^{-3/2})^d
$$
relative to the input, with $C_A e^{C A n/L} L^{-5}$ available for
two contracted letters. The leading term with all six first
sensitivities also uses this bound, by (10.30) on whole direction
arrays. Higher sensitivities, deviations from the leading
sensitivities, derivatives of end kernels and fixed-$Z$ density
derivatives cost $C_{L,h}(1+b)^C t$ after summing with the spare
cover and slot gains. In particular (4) at fixed $Z$ contains a
positive derivative of the covariance. The loss (3) uses only a
further cover reserve. There are $L^4$ anchors over one parent.
For $n^3\ge L$ the spare $e^{-c n}$ absorbs $L^5$. For $n^3<L$
and $d\ge4$ the end estimate leaves $C_A L^{-2}$ after the
preimage count. For $d=2$ contracted it leaves $C_A/L$.
The charge restriction excludes unequal particle and hole counts
at degree two.

For a short scalar use the real gauge (13.6) inside its invariant
evaluation and the two paths of (13.7)–(13.9). Along the noise path
the ordinary guards apply. On the interpolation to the stationary
extension and the radial path the fine curl is bounded by
$C L^{-2}t'+ C_L(1+b)^C(t^2+t e^{-c_L b})$ with chart errors of
order $C_L(1+b)^C t^2$. Thus both paths are internal for large
$L$ and delayed coupling. Through four tested derivatives the
first noise Taylor term integrates to zero by simultaneous
$Z\mapsto-Z$, also for the even complex density and its fixed-$Z$
derivatives. The second remainder costs
$C_L(1+b)^C(g/t)^2$ and uses at most six derivatives.
For orders five and six apply the first sensitivity bound directly
without expanding the inherited function further.

For the deterministic Taylor terms, (13.10)–(13.11) give
$C/L,C/L^2,C/L^3$ for the constant, linear and remainder parts
of a response. Color invariance kills the scalar gradient.
Differentiated gauge invariance then kills a Hessian against any
gradient, including constants on the lift. For constant $c$ and
affine $d$ apply the site gauge with logarithm
$ts(x-o)^\mu c_\mu$ with the link and site components paired to the links with logarithms
$t(sc+s^2d)$. The linear term cancels. The coefficient at order
two is affine, since the quadratic bracket of the same site
potential with itself vanishes. The scalar Taylor series on that
field therefore vanishes through order four. In the original
series, first take $d=0$, then vary $d$. This gives the three
zeros (13.12) and their polarizations. At orders two, three and
four the smallest sums of powers of $L^{-1}$ that can survive
are respectively $2+3$, $1+1+3$ or $1+2+2$, and $1+1+1+2$.
Five responses already supply five powers. The result per input
anchor is
$$
 C L^{-5}+C_L(1+b)^C(t+S_y^{-2})
$$
times its cost. This proves the scalar part of (13.13) with the
needed coupling change.

For two open letters cut the attached lengths at $c_L b$ and
use the common hull of inherited §§3–4. The omitted terms cost
$C_{L,h}(1+b)^C e^{-c'_L b}$ relative to the input. Transport
both indices to the root and put the inverse paths on the ends,
including all their guards. A constant gauge potential is a
gradient of a site-linear function vanishing at that root.
Hence the first derivative of this tensor on a constant potential
vanishes. The change from the flat tensor costs at most
$C L^{-2}+C_L(1+b)^C(t+S_y^{-1})$, by Taylor through first order
in value and first derivative, and by two first sensitivities
or a higher sensitivity at larger orders. With the end and anchor
factors $L^4 L^{-3}$ this has the required size.

Replace the remaining flat tensor's kernels by their flat rows and
use one common transporter per output displacement. The path and
kernel errors have the explicit factor $C_{L,h}(1+b)^C t'$, and
the mask differences meet flags. Now complete the **numerical**
flat sum on the cover, subtracting the added tails on that same
mask. On the short lists the spin signs multiply to the common
endpoint sign. All added winding walks are in the length tail.
In inherited (5) the translation kernel is the projected kernel
of cancellation §1. Its twice-weighted row bound follows by
averaging over first sites, so the number of original anchors
cancels the volume divisor. Apply cancellation (2) on the whole
lift before restricting the output displacement. This gives
$C\eta/(h^2 L)$ with the second moment included. Restoring $h^2$
and the bounded cover costs gives $C_A\eta/L$, without a
polynomial in $b$ multiplying this leading constant.
Together the error coefficient can be taken at most
$$
 C_{L,h}(1+b)^C\{g(1+S_y)^C+S_y^{-1}
                     +e^{-c_L b}+e^{-c_L S_y^2}\}.
$$
It tends to zero. This proves the sharper conclusion.

## 6. Initial step, with a separate parameter domain

Here $z$ denotes the bare gauge coefficient $\beta+2\kappa$ in
startup (1), where $\kappa$ is the collar slope. Assume
$y/2\le\operatorname{Re}z\le2y$ and $|z|\le3y$ at fixed tests.
Use the initial Wilson data with $r_2=0$, selector length and
$0<b_f<\min(1/8,c_d/16)$ of Lemma 16.1. The **vector** identity
is startup (1), with regular rooted bound and exceptional hit
$$
 C(1+b(y))^C\{yt^5+yt^3 e^{-c b(y)}+t^4\},
 \qquad C e^{-c S_y^2},                                             \tag{8}
$$
respectively. The regular entries have zero value and full zero
Hessian. This domain only serves initialization.

In (16.1) the rightmost covariant cube difference of the projected
plaquette is the higher-order part of the cube product identity.
It has two actual chords by (15.5). An exchanged neighboring pair
of steps also introduces one plaquette difference beside the original
chord. Thus the identity (16.2) with (16.3) survives multiplication
by $z$. The relaxed selector exponential is paid by the preassigned
path decay. In (16.4) one has the fourth-order chord-square difference,
a product of the first-order row with a correction, and the correction
square. The selected remainder starts at degree three. On good
supports use (16.5) on the long tails. For the short paths use
the degree-four conversion (15.2) on the lifted hulls with the
prescribed cubic and quartic subtractions. Matching is a summed
identity, so these estimates give $C(1+b(y))^C |z|(t^5+t^3 e^{-c b(y)})$.
An indicator difference sees a flag and before attachment costs
$C(1+b(y))^C |z|t^3$. The sign in the exponent is minus the
residual action. The good collar logarithm of startup §2 has zero
constant and first derivative in $r_p^2$ at zero and contributes
$C t^4$ including six normalized derivatives.

On a failed plaquette of chord $r_p>t$ the remaining price is
$r_p^2/2-b_f t r_p\ge3r_p^2/8$. At $r_p\le t$ with failed
relaxed selector it is $(1-c_d)r_p^2/2\ge0$. At least $m/4$
plaquettes fail for $m$ flagged sites, giving exponent
$-3S_y^2m/64$ or smaller. Keep the whole collar factor at incident
plaquettes, with cost at most $e^{96\kappa m}$ including zeros.
No division by that factor is made. The hybrid changes from the
repaired to the microscopic occupied state use the identity column
and the two projections of startup §3. The supports of distinct
groups cannot change the same plaquette. On positive support all
intermediate fields are admitted. Elsewhere the bounded extension
is multiplied by a zero when the original product vanishes.
Their total cost per group is at most $\exp(C_h(1+b(y))^4 m)$,
including possible changes of rank. The remaining placements and
indicator attachments obey (6) with the top-scale cover. Each
connected exceptional support contains a supplying flag. Retaining
the exact assigned tests proves (8). The ordered state changes
restore the original ket, so words applied on its left retain
their contacts. This is the extension of Lemma 16.1, without its
scalar-only output restriction.
## 7. One odd insertion

Keep the real fitted step and **all** unmarked adjustments fixed.
Take the norm of [local §1](overlap_division_local_dec24.md) for
one label of radius one at a specified fine root. Let $G$ be an
increment of the regular exponent or exceptional packing entry with
that root in its support, gauge invariant including the slots, with
odd charge $1$ or $-1$ modulo four. The first bare column may instead
be a raw single-slot stencil of
[insertions §2](overlap_division_insertions_dec24.md).
The output increment $T_sG$ is taken at the parent, with the same
types of regular and exceptional entries. There is no scalar.
Outside the zero-wave principal expectation its norm at the prescribed
exponent is at most
$$
                     p(g+|z|)\|G\|.                                \tag{9}
$$
Thus the reduction of [linear §2](overlap_division_linear_dec24.md)
holds without assuming smallness of the distinguished input or a
bound on the number of fine sites. With the flat end estimates of
linear (2) and the curvature reading $P_{7/2}$ of insertions §2 it
gives
$$
 \begin{aligned}
 \|T_s G\|_A&\le C_A L^{-7/2}\|G\|,\\
 \|T_s G\|_A&\le C_A L^{-9/2}\|G\|\quad(P_{7/2}G=0),\\
 \|P_{7/2}T_sG-L^{-7/2}(t'/t)P_{7/2}G\|
    &\le C_A L^{-9/2}\|G\|.                                        \tag{10}
 \end{aligned}
$$
For the bare column take its coefficient norm and its prescribed
reading in the first and third lines.

**Proof.** Put a single odd square-zero source on the left of the
ordered slots of $G$. It has no contraction. Every complete factor
is even. In the regular exponent the coefficient is obtained by
selecting one occurrence. In a specified packing replace its selected
entry once, retaining the assignment and all exclusions. For a
contraction delete the two slots with the sign of their ordered
permutation, also moving the source to the far left with its exterior
sign. A complete unmarked factor crosses the source with even parity.
A surviving single open slot in its original position has sign $+1$
from this operation. Every contraction removes opposite charges.
Each comparison change has charge zero modulo four on its component.
The result therefore carries the input's odd charge, excluding
scalar extraction even on an exceptional component. Doing the
calculation in the two opposite charge subspaces and adding gives
the same result for their sum.

In the applications of (6), distinguish the vertex carrying this
source. Its sum is bounded by $p\|G\|$ using (5) on the **whole**
input with the given label. All other vertices use the ordinary hit
bound. There is exactly one distinguished occurrence at each of the
three tree estimates, including the case in which an omitted regular
cluster carries the mark in the exclusion correction. The rooted
series with $k$ ordinary vertices is bounded by
$p\|G\|(4(2b+1)^4R)^k$. The factorial is $1/k!$ at this rooting.
Choosing the distinguished vertex in a packing uses its disjoint
assignment and the same positive overcount. It never requires a
sum over $L^4$ fine preimages. Increase only the ordinary majorants
by $\epsilon_*/g$ as in §4. Every additional vertex consequently
costs at least one restored $g/\epsilon_*$ in the bound. An
exceptional increment or a nonprincipal branch of the distinguished
occurrence itself brings a compulsory product or a distinct tail
event. Its linear weight is retained and this gain alone pays any
fixed power of $g$. Mask attachments to unmarked adjustments have
the same property. On the remaining singleton the column difference
from zero wave costs $p|z|\|G\|$ by the analytic bound of
[wave §2](overlap_occupied_wave_dec24.md). This proves (9).

At the first step place the raw word to the **left** of both lists
as in [sites §2](overlap_division_sites_dec24.md). Use the raw
argument rows of rectangular (6)–(7), with no added projection at
that end. Include the third list explicitly in every target, enlarging
$b_L$ by a fixed factor. With the clover split into its regular part
and complement, the latter has coefficient bound $C/(h t)$ at the
bare level. Assign to the first failed incident site in a fixed
order and join the other touched entries. The factor relative to
the column norm is at most $C_{L,h}(1+b)^C t^{-1}e^{-c S_y^2}$ by
§6. This pays (9), including changes of rank. The output again has
only the projected slot types.

For completeness, in the principal integral increase $h$ to make
$b_L/h^2\le L^{-8}$. For $d$ odd letters with $q$ contracted pairs
the leading estimate is at most $C_A^d L^{-3(d-2q)/2-8q}$ with the
input cover reserve. Thus all $d\ge3$ give $C_A L^{-9/2}$, and the
long covers have the spare $e^{-c n}$ as in §5. For one short slot
transport its color to the root and apply (13.6) on the common
hull, retaining the inverse transport at the end. Color invariance
kills its flat value. A constant or curl-free affine response is the
gradient of a potential vanishing at the root. Its first variation
vanishes exactly. Through the higher derivatives, differentiating
the gauge identity in logarithms divided by $t$ costs
$C_L(1+b)^C t$ times the input norm on every term in which the
gauge vector is differentiated. This uses at most five derivatives
of that identity. Taylor to six total arguments as in linear §4
bounds the integral remainder by $C L^{-6}$ plus the vanishing
errors of (13.7). Thus only the first curvature derivative has
order $L^{-2}$, with other terms bounded by $C L^{-3}$ before
the open end. The leading curl of an affine test is
$L^{-2}t'/t$ times its coarse curl by (13.10) and the zero alias
of the stationary gauge extension.

Before taking a common row use the mask correction of linear §2
on the entire ball. A nonzero correction attaches to a supplying
flag and costs its exponentially small gain times a polynomial.
Insert the flat fine band projection on the slot as in linear §3.
The end has that range, so the insertion leaves the product
unchanged and costs bounded second moments by the free strip.
For an end starting at displacement of length $D$ from the marked
root, the change to the root row in the outgoing second moment is
bounded by $C L^{-5/2}(1+D)^2$. For $D\le L$ telescope the first
difference bound of linear (2). For $D>L$ use the two individual
row bounds $C L^{-3/2}(1+D/L)^2$. Complete the numerical sums
on the cover with the subtracted length tails of §5. The common
root row then acts on the sum of the projected curvature derivatives.
It transmits the constant test by $L^{-3/2}$ with the same spin
rotation on both levels. If this sum vanishes, only the difference
bound and the $L^{-3}$ terms remain. The two powers are therefore
$L^{-2-3/2}$ and $L^{-2-5/2}$, and the multiplier in the last
line of (10) is $t'/t$. All errors in (9) and from the short
interpolations can be reduced below $L^{-10}$ times the original
input norm after the fixed choices. This proves (10).
Changing the common lift changes the odd input and output by the
same spin transition. None of the steps requires a physical
spinor mode at zero momentum.

Signed by OpenAI Codex GPT-6 /root under Li Botao. Internal derivation
using the stated November estimates. No new grade or formal verification.
