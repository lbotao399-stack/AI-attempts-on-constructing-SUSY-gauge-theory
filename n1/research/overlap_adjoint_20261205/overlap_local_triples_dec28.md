# Fully shifted cubics containing a local column on the original signed law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3e09984f40a0a2523db2e4c840f38e87e19359dd**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Contacts (1)–(2)](overlap_cubic_contacts_dec28.md)
  **40131377a7273332bb1858c04c5c6b6e4044d1d0**.
* [Triple (1)–(5)](overlap_ward_contact_triple_dec28.md)
  **dda31d028e02d17063eff537620e3fdbbe68ce2a**.
* [Complement (1)–(4)](overlap_ward_contact_measure_dec28.md)
  **cd905825f69e26e4fb99b9ab1ba9c2c936f52f3b**.
* [Modulus (3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Table (1)–(2), §4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Local (3)–(5), §§2, 5](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Variation (2)](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Joint (1)–(4)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Profiles (2)](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Moments (2)](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Faces §§2, 4](overlap_slice_gaussian_dec23.md)
  **c920957dcf576c378a5e22941f9d35d52ec70686**.
* [Mesh (3)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Schedule §5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.

## 1. A microscopic reading before summing its site

Use [Contacts (1)–(2)](overlap_cubic_contacts_dec28.md) for the prescription
and [Triple (2)](overlap_ward_contact_triple_dec28.md) for the exact
coefficient on three shifted positions. We prove vanishing of the **raw**
fully consumed cubic if even one of its three columns is local. In particular
the other two columns can be different moving elements of the full nested
counting balls. We also allow simultaneous fully consumed cubics. The
complement here is that of Complement (1), with the actual elementary rows
and output. Section 5 gives the boundary of that assertion.

Fix the selected period $d$ and retained level $t$. Use $a=a_N$,
$n=d/a$, $y=x_N$, $M=a_0/a$ and the original gauge integration with
all conditional draws $d\mu$. The top inverse coupling $\beta_N$ of
Modulus and the bare $\beta$ of Table lie between fixed positive
multiples of $y$ by the fixed collar shift and Table §2. Denote by
$\mathbb E_0$ the unmarked microscopic vacuum mean. The full unmarked
centered output $T$ gives $d|\rho_t|=\|T\|\,d\mu/\mathcal Z$ with the
single original denominator $\mathcal Z$. In particular
$\int d|\rho_t|\le C_{t,d}$.

Let $h_{i,v}$ be one of the sixteen local color columns of Moments §2
at fine site $v$. Use the original rank choices, including the values
on the deficient sets. For every one of them

$$
 \sup_v\int |h_{i,v}|^2\,d|\rho_t|\le C_{t,d}.                         \tag{1}
$$

Here one needs a fixed site, not the average in Local (3). Insert
$H_v=|h_{i,v}|^2$ with one commuting square-zero variable. Use the
total sum over anchors for an occurrence at a prescribed site in
Local §2. The whole first step with the fixed Borel stencil held in
the link density costs $Q$ with $Q\le C_\eta M^\eta$ for every
$\eta>0$. This includes the bound $C(1+y)$ on $H_v$ and the
Jacobian and first-push moments of Local (5). No derivative falls
on a polar factor or frame. After extraction of the number there
is only a linear, even direction. Its next total bound contracts by
$C_j L^{-3}\le1/4$ in Local (4), with no child count. In fact
$C_j L\le L^{6/5}/2$ gives $C_jL^{-3}\le L^{-14/5}/2$.
For the step of index $j$ here $L$ is its actual ratio. The first
ratio costs only a subpower by the schedule. A fixed number of
early levels is absorbed at fixed $t$. The cost of the remainder
at $t$ is thus at most $C_{\eta,t,d}M^{-14/5+\eta}$.

Let $c_t$ be the accumulated number. The empty reading on the
remaining history gives $\mathbb E_0 H_v-c_t$ with this bound by
the one-label argument of Local §5. The complete-line reading
$\xi_t$ in Variation (2) gives
$\int H_v\,d|\rho_t|-c_t\int d|\rho_t|$ with the same bound
after including $2^{3V_t}$, where $V_t$ counts the sites at $t$.
Both estimates concern the remaining increment in the normalized
density and packing of Local §5, at the same fixed level. Every
previously extracted number multiplies the unchanged unmarked
coefficient. Hence

$$
 \left|\int H_v\,d|\rho_t|-
       \mathbb E_0 H_v\int d|\rho_t|\right|
           \le C_{\eta,t,d} M^{-14/5+\eta}.
$$

Moments (2) with the four-axis transfer in Table §4 proves (1).
The argument does not use translation invariance of $|\rho_t|$
or its domination by the vacuum law.

## 2. Three local factors

Put $\ell_\beta=1+\log\beta$, $\delta=\beta^{-1/60}$ and
$R=C_1\sqrt{\ell_\beta}$ with $C_1$ fixed sufficiently large. For
each column, uniformly in $v$,

$$
 \mathbb E_0 (|h_{i,v}|-R)_+^2\le C\delta^2,\qquad
 \beta_N^{-1/2}\mathbb E_0 |h_{i,v}|^3\le C y^{-1/30}.             \tag{2}
$$

The bounded columns satisfy the first inequality with zero on the
left eventually. For the others retain the norm, rather than the
product, in the clamp argument of Moments §2. Use its
boxes of side between $B=\lfloor\beta^{1/12}\rfloor$ and $2B$.
Use the norm on the site list divided by $n^2$. Bad and omitted
sites cost $C\delta$ in this norm, including crossing squares, off
the exceptional set there. On the remaining interiors the actual
linear columns differ from the Gaussian columns by at most $C/B$.
Projection onto the radius-$R$ ball gives distance $(|h|-R)_+$.
For a fixed good subset the normalized norm of these distances on
the Gaussian columns has Lipschitz constant $C/n^2$ in the independent
normals by the bounded face map and curl projection. Its mean is at
most $\delta$ by the one-site Gaussian tail and Cauchy–Schwarz.
At excess $\delta$ the cost is at most $\exp(-c n^4\delta^2)$.
The sum over good subsets and the box comparison cost at most
$C n^4\ell_\beta/B$ in the logarithm, with the outer cut cost
$C(1+\beta)n^3$ of Moments. Each divided by $n^4\delta^4$ tends
to zero. Thus the full normalized squared excess is at most
$C\delta^2$ except on a set of pure probability at most
$C\exp(-c n^4\delta^4)$.

Use the four-axis log second moment of Table §4,
$C n^4(\ell_\beta^2/\beta+\ell_\beta^{17}/\beta^2)$, and
Cauchy–Schwarz. The exceptional expectation of the squared excess
is at most $C\beta\exp(-c'n^4\delta^4)$ since $|h_{i,v}|\le C\sqrt y$.
Translate the seam by the determinant-one spin change on the
original vacuum. This proves the first bound. For $u=|h_{i,v}|$ use

$$
 u^3\le 2R u^2+4C\sqrt y\,(u-R)_+^2,\qquad
 \frac{R}{\sqrt{\beta_N}}\le C y^{-1/30}.
$$

The first inequality holds below $2R$ by its first term and above
$2R$ by $u\le2(u-R)$. Now use the second moment of Table §4.

For the normalized absolute third moment over sites put

$$
 Y_i=\beta_N^{-1/2}a^4
       \sum_{\substack{v\\\mathrm{fine\ sites}}}|h_{i,v}|^3.
$$

It is a fixed-stencil gauge-singlet average with polynomial Borel
envelope. By Local (3), $\int|Y_i-\mathbb E_0Y_i|^2\,d|\rho_t|
\le C_{t,d}a^{5/2}$. Its pointwise bound is $C_d y$.
For each fixed $2\le q<\infty$ the integral of the $q$th power
of the difference is at most $(C_d y)^{q-2}C_{t,d}a^{5/2}$.
The bounded mass of $|\rho_t|$ handles $1\le q<2$. By (2),

$$
                \|Y_i\|_{L^q(|\rho_t|)}\le C_{q,t,d}y^{-1/30}.      \tag{3}
$$

## 3. A local column and a transported column

For $v$ the actual transported column **before** its half power,
use counting norm $\|v\|_2$ and entry $v(u)$ at site $u$.
For any fixed shift $l$ in fine lattice units put

$$
 D_l(v)^2=\sum_{\substack{u\\\mathrm{fine\ sites}}}
              |h_{i,u+l}|^2 |v(u)|^2 .
$$

We claim the uniform estimate

$$
                    \int D_l(v)^2\,d|\rho_t|\le C_{t,d}.            \tag{4}
$$

To see it, average the nonnegative expression using the independent
site rotations of Joint §2 and Table §3 before inserting any other
factor. The color norm at $u+l$ is unchanged. After removal of the
common rotation at $u$, terms with distinct roots have zero cross
expectation. This includes a path with no steps, since the common
rotation removed from that entry leaves its own root action. All
rotations on the retained coordinates preserve the Hilbert norm.
At the same root $X$ and ternary sides $h\le h'$ the absolute
overlap on summing the sites is bounded in the integral by

$$
 C_{t,d}\,|w_{h,X}|\,|w_{h',X}|\,h^{-2}(h')^{-2}h^4
       = C_{t,d}\,|w_{h,X}|\,|w_{h',X}|(h/h')^2 .
$$

Here $w$ denotes the deterministic weights of Profiles (2).
After the rotation average bound both profiles and both transports
by one and use (1) separately at each shifted site. No conditional
independence of the links is used. The matrix on width indices
with entries $3^{-2|j-k|}$ has row sums at most
$1+2/(9-1)=5/4$. Summing with the original square budget proves
(4). A fixed extra grid uses its own counting bound. For a ray use
the site bound $Ca^2$ and (1). Add the finitely many types in the
square norm. The argument works for each shift across spin seams
because all magnitudes are periodic. The sites of the shifted
local factors may lie on the transport.

For any column $v$ of Table, including a local one, we also have

$$
       \left\|\,\|v\|_2\,\right\|_{L^q(|\rho_t|)}
                                     \le C_{q,t,d},\quad 1\le q<\infty.       \tag{5}
$$

This is the argument in Table §4 using Joint (4) for the paths
and Local (3) for the squared local columns. Pointwise the same
norm costs at most $C_d(1+\sqrt y)$ by summing the fixed-width
bounds with counting Cauchy–Schwarz over at most $C(1+y)$ widths.

## 4. Restoring the exterior coefficient

Assign the three **distinct** shifted labels of Triple (2),
of which $j$ are ordinary, with at least one local. Write $K$
for the sum of absolute bounds after the grouping of Triple (3),
over sites, offsets and all six assignments. Allow any fixed
moment $(1+|l|+|m|)^s$, $s\ge0$, on the two offsets $l,m$.
The same estimate holds on subsets of the actual three fine sites
and physical root. Keep the **whole** nested column $v(u)$ inside
each modulus, including the sum over its roots and widths. A site
mask does not pick summands of this column. We resolve only the
bounded number of column types or the absolutely summable outer
expansion of Schedule §5. The original coefficient keeps its signs.

* With three local columns, at fixed offsets the bound after
  $a^{-j}$ and before the summable kernel factor is at most
  $C\beta_N^{-1/2}a^4$ times the site sum of the product of
  three shifted absolute local entries. Use counting Hölder with
  exponents $3,3,3$ and (3) to obtain
  $$
           \|a^{-j}K\|_{L^q(|\rho_t|)}\le C_{q,t,d,s}y^{-1/30}.      \tag{6}
  $$
* Otherwise take one local column $a^2 h_i$ including its
  bounded deterministic multiplier, one path $v$ and the other
  column $v'$. Permute positions in the estimate only and
  translate the path site to $u$. Triple (3)–(5) and counting
  Cauchy–Schwarz give
  $$
  \begin{aligned}
  a^{-j}K
  &\le C_s\beta_N^{-1/2}
   \sum_{\substack{l,m\\\mathrm{relative\ offsets}}}
      e^{-c(|l|+|m|)}
      \sum_{\substack{u\\\mathrm{fine\ sites}}}
          |h_{i,u+l}|\,|v(u)|\,|v'(u+m)|\\
  &\le C_s\beta_N^{-1/2}
   \sum_{\substack{l,m\\\mathrm{relative\ offsets}}}
         e^{-c(|l|+|m|)}D_l(v)\|v'\|_2 .
  \end{aligned}                                                       \tag{7}
  $$
  The linear changes of the two offsets and the fixed moment
  only decrease the available exponential rate. In particular
  the $a^{-2}$ in Triple (5) is canceled **once**. With (4)–(5)
  we have for any scalar $B$ on the history
  $$
         \int a^{-j}K |B|\,d|\rho_t|
            \le C_{s,t,d}\beta_N^{-1/2}\|B\|_{L^4(|\rho_t|)} .       \tag{8}
  $$
  Alternatively bounding $|h_{i,u+l}|$ by $C\sqrt y$ gives
  $\|a^{-j}K\|_{L^q(|\rho_t|)}\le C_{q,t,d,s}$ for every fixed
  finite $q\ge1$. Neither estimate requires a fine site bound
  on the other two path profiles beyond their original budgets.

Choose $r\ge1$ disjoint such triples, $r_0$ of them all local,
and write $J$ for the total number of ordinary labels consumed.
Take the term in which exactly these three slots at each designated
cubic come from the linear shifts. Apart from the prescribed
cubics let the remaining list $I$ and product $Y$ be as in
Complement §1. Thus the full elementary list, including other
local columns and any allowed shared births, is retained together
with the output, and the additional clover sums there are permitted.
Include bounded gauge and graph observations. The triples require
no mutual support separation. For this term the integral of the
norm with the actual $Y$ in the original vacuum units satisfies

$$
 \boxed{\displaystyle
  \frac{1}{\mathcal Z}\int |Y|\,
       \left(\prod_{\substack{1\le i\le r\\\mathrm{triples}}}K_i\right)
       \|[\widetilde{\mathcal Y}]_I\|\,d\mu
   \le C\, a^J y^{-r_0/30}
            \begin{cases}
            1,& r_0=r,\\
            \beta_N^{-1/2},&r_0<r .
            \end{cases}}                                            \tag{9}
$$

Indeed the complementary coefficient is exactly the one in
Triple §3 by ordered extraction on the disjoint labels. Thus
it uses the common correction on the remaining equation list
and its original joint noise. It requires the same kernel-line
saturations. For the error of replacing it by $[Z_{\rm c}]_I T$,
use Complement (1) with the fixed pointwise polynomial bounds
on all $a^{-j}K$ from the site envelopes and (5). For the all-local
case use the direct bound on $Y_i$. The resulting
$C a^J(1+y)^C a^{1/100}$ fits (9).

For the main term the measure is now exactly $|\rho_t|$.
All fixed moments of $|Y|$ and $|[Z_{\rm c}]_I|$ are bounded by
Complement (2) at empty list and Table (1). Apply (8) to one
mixed triple if present. Use Hölder on the remaining product
in that fourth norm, with (6) on every all-local triple and
the uniform bounds after (8) on all remaining mixed ones.
With only all-local triples use Hölder directly in the integral.
This proves (9) before a push to observations or insertion
of a uniformly bounded test. The constants include the fixed
profile norms, levels and period. Neither $p_0$ nor any source
coefficient was divided out.

## 5. Scope

The two opposite signs on the gauge equation and sixth part
are retained separately. Formula (9) also applies to jointly
bounded site multipliers on the consumed slots and bounded
observations. For measured coefficients use the absolutely
summable expansions with their original norms in Schedule §5.
Zeros on one portion of an assignment give the same bounds
on its complement. An actual term after multiplying by the
mask or restoring the original direct hits therefore obeys
the same limit. A residual factor after removing the consumed
labels may be a bounded retained reading as in Complement §3.
An additional unintegrated microscopic Ward sum is outside (9).
The next proof treats separated microscopic supports.

A triple with no local column still needs its own estimates.
For example the factor $a^{-2}$ of Triple §4 on concentrated
path profiles is not canceled by (7) in that case. No estimate
here puts a new restriction on the elementary square budgets.
Single and double shifts are different coefficients.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
