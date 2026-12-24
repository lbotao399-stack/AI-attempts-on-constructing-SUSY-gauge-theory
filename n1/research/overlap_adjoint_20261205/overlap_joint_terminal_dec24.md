# The full retained density and the scalar top word at positive mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [cells (1)](overlap_joint_cells_dec24.md) and
[chain (1)–(2)](overlap_joint_kernel_dec24.md) through
**0be9c40e7eede4b584e872efe3425bbcdff5de54**.
Keep $e^{-B\beta}\le m\le e^{-b_0\beta}$, $i\ge j$,
the original $\mathbb P_m$ and $\epsilon=10^{-8}$.
Here it is useful to keep the norm of the **entire**
terminal algebra, with its actual top insertion in the
denominator test of [terminal normalization](terminal_normalization_equivalence.md).

## 1. An estimate with the rank displayed

At any single width $3\le h=3^k\le N/32$ take any
deterministic selection of whole sites with $r$ spin-color
coordinates. In this section $Q$ consists of just these
rows of $Q_h$, $P=Q^T Q$ and $c_h=(1-h^{-1})/2$.
Use even site count for the original positive orientation.
For any bounded gauge observation take the measure $\nu_S$
of the ordered product of retained fields on the subset
$S$ of these coordinates, in the original integral divided
by $Z_m$. One may observe even the full array of fine links.
Write $\nu_\varnothing$ for the observed probability and
$l_S$ for the ordered moments of the centered kernel with
field covariance $-c_h C^{-1}$. Thus $l_\varnothing=1$.
With $s$ the size of $S$, we have
$$
 \boxed{\displaystyle
 \sum_{\substack{S\subset\{1,\ldots,r\}\\\mathrm{coordinate\ sets}}}
 c_h^{-s/2}\|\nu_S-l_S\nu_\varnothing\|_{\rm TV}
 \ \le\ C\,2^r r^2
    \left(1+\frac1{hc_hm}\right)^{r/2}
                         \sqrt\ell\,\beta^{-\epsilon/16}.}          \tag{1}
$$
Total variation denotes mass. This bound controls the
density in the retained Grassmann variables as well. The
ordered word on $S$ reads the complementary coefficient
of that density up to a sign of modulus one, on multiplying
and integrating in the common order. Integrating the other
retained fields first reads the actual marginal.

Indeed in left-source order scale each retained coordinate
by $c_h^{-1/2}$ for this estimate. By the chain its exponent
matrix is
$$
          C^{-1}+(hc_hm)^{-1}Q G C^{-1}Q^T,\qquad G=mD_m^{-1}.
$$
The second term has norm at most $(hc_hm)^{-1}$ and
each entry costs at most $C(hc_hm)^{-1}\sqrt\ell\,
\beta^{-\epsilon/16}$ in first absolute moment. Apply
cells (1) to the column $C^{-1}Q^T e_p$ for coordinate
vector $e_p$, then use Cauchy–Schwarz. Interpolate in
this term from zero to one. On an even nonempty subset
the derivative has $\binom{s}{2}$ terms, each this entry
times a signed Pfaffian of norm at most
$(1+(hc_hm)^{-1})^{(s-2)/2}$ by squaring the Pfaffian
and bounding its determinant. Odd moments vanish and
the field-order sign does not affect the bound. Integrate
the derivative, take the full fine variation first and
push forward. This proves (1).

For example take any fixed $\sigma>0$ and $ah\ge\sigma$.
With $a/\sqrt\ell\le m\le a$ and
$r\le\epsilon\ell/[256(1+\log\ell)]$, the right side
of (1) is bounded eventually by $C_\sigma\beta^{-\epsilon/32}$.
In fact $\log(1+(hc_hm)^{-1})\le 1+\log\ell$ eventually
and $r\log2\le r(1+\log\ell)$. This includes any fixed
rank. At fixed positive $r$ it also suffices to take
$a\beta^{-\epsilon/(32r)}\le m\le a$ by the same bound.
In particular the positive mass is common to the sea
and every retained insertion.

## 2. The scalar and the induced law

For the top word, integration at fixed links reads the
constant term of the actual composed kernel. By
[fixed resolution saturation §1](fixed_resolution_saturation.md),
blob **cc8b2e0e26c2a30a0c4daee11a8abca7ce5aaf52**,
with $D_m$ in the fine quadratic term, its density is
$$
                 c_h^{r/2}\operatorname{Pf}
                       \left(C[D_m+(hc_h)^{-1}P]\right).
$$
The positive orientation holds because the spin charge
has Pfaffian $-1$ per spin block, there are three colors
per site, and the selected site count is even. The centered
answer is $l_{\{1,\ldots,r\}}=c_h^{r/2}$. In particular the
exact statement in the two regimes following (1) is
$$
 \boxed{\displaystyle
  1\ \le\
  \frac{\int\operatorname{Pf}(C[D_m+(hc_h)^{-1}P])\,d\mu_\beta}
       {Z_m}
       \ \le\ 1+C\beta^{-\epsilon/32}.}                            \tag{2}
$$
For the lower bound $D_m$ is strictly accretive and the
shift preserves the Majorana symmetry and real orientation.
The ratio at fixed links is
$|\det(1+(hc_h)^{-1}QD_m^{-1}Q^T)|^{1/2}$.
The compressed inverse is accretive, so every singular
value of the matrix in the determinant is at least one.
The upper bound uses (1) for the entire top word. Dividing
the shifted density by its own total mass therefore gives
a probability within $2C\beta^{-\epsilon/32}$ in variation
of $\mathbb P_m$ on the **whole** gauge space, by adding
and subtracting its density in the original units.
At $i=j$, $h=3^j$ this includes the entire rank
$12\cdot32^4=12\,582\,912$ terminal lattice with no
remaining fermion coordinates. The top measure divided
by $Z_m$ has mass tending to $2^{-6\cdot32^4}$.

## 3. Fixed physical observations

At fixed rank and a fixed positive physical width take
a fixed finite set of straight retained gauge products,
subdividing into $q$ distinct nonempty bond-disjoint
segments of fixed physical lengths in the prescribed lift.
Include every retained edge on a fixed terminal lattice
if desired. In the original window $a/\sqrt\ell\le m\le a$,
[slabs (1)](overlap_thermal_boxes_slabs_dec23.md),
blob **dadc6fd1cae20e66438d32f4b2e4da8651dd6cfd**, gives a
variation error at most $Cq^{3/2}\ell^{20}\beta^{-1/16}$
to product Haar, since $\beta^{1/10}\ge\sqrt\ell$
eventually. Apply (1), then this bound to the centered
terms. Replacing $c_h$ there by $1/2$ costs $C_r/h$
by their finite powers. Thus the full joint limit here
is the centered Grassmann kernel with covariance
$-C^{-1}/2$ times product Haar. Repeated and reversed
products always use the same edge variables.

For compact lifted tests the bound is uniform on all large
physical tori. In the volume-first order use any of the
subsequences of [state §§2–4](overlap_thermal_boxes_state_dec23.md),
blob **4d3a39923d06b5863070928c624cde65b970f997**, at each
fixed cutoff and mass. All path products in $Q$ at that
cutoff use finitely many links. The finitely many inverse
entries are bounded local limits there by state §1. Hence
the coefficients pass in variation on the observed links,
and the same bound passes to the inner limit. The subsequent
spacing limit agrees with the joint limit and with taking
the spacing limit first on each sufficiently large fixed
physical torus, then increasing its size. No uniqueness at
a fixed cutoff is required.

At $m=0$ the shifted Pfaffian still gives the exact
undivided coefficient. The inverse argument for (1)–(2)
does not include the vacuum-null open set in fixed
resolution saturation §3. In particular dividing two
separate extensive pressure estimates cannot transfer (2)
to the massless denominator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
