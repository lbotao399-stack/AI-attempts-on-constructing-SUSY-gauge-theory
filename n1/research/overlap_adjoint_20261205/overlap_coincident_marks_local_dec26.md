# An explicit local spin coefficient for the two equation contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use November §§7.1 and 118, in particular Proposition
118.6 and Lemma 118.7 on pp. 954–955. Keep the full
real trajectory and all hypotheses in the following
adjoint estimates.

* [Joint (1)–(8)](overlap_coincident_marks_joint_dec26.md)
  **a3348140cdf037f67baf19cd973978ded77665be**.
* [Passage (1)–(6)](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Probes (1)–(3)](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Source §§2–4](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Cover §§1–4](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Short §§2–3](overlap_coincident_marks_short_dec26.md)
  **0b96b8700d3fddc70fd4a95ace221cf8b8d4e113**.
* [Amplitudes (3)](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Block (2)–(4)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Retained (1)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Step §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Marks §§2–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products §§1–3](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Comparison §§1, 4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Line §§1–3](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Words §§1–2](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Paired §3](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Translations §1](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

## 1. The coefficient

In the experiment of Joint §1 consider the exceptional
source term $\mathcal R_{s,N}(\xi)$ of Joint (2).
Use the same physical period $d$, fixed level $s$,
widths, microscopic spacing $a=a_N$, $M=a_0/a$,
$y=x_N$ and both current labels on the massless
four-axis antiperiodic adjoint Majorana overlap with
periodic SU(2) links and trivial center background.
We give a formula involving six numbers per ordered
pair of current components. Their use below does
not assume a limit of the numbers.

Use one component with a scalar test $f_i$ for
each mark $i=1,2$, extending by linearity to the
fixed spin and current combinations. A scalar
test here is the coefficient of that component
in a lifted test, with the prescribed spin transition.
Use bounded first derivatives in addition to the
bounds of Joint. At a microscopic site $z$ write
the actual row of Joint (2) in components as
$$
          u_{i,\alpha}(z)=a^{1/2} f_i(az)\,U_{i,\alpha}(z).
$$
Here $\alpha$ labels a spin component and each
$U_{i,\alpha}$ is a three-component color column
of clovers with all the numerical multipliers.
This separates the existing site coefficient before
testing, without division by $f_i$. Write the
pre-centering bilinear in that same equation as
$$
 O_{12}^{[2]}(\lambda)=a
  \sum_{\substack{z\\\mathrm{sites}}}f_1(az)f_2(az)
    \sum_{\substack{\alpha<\beta\\\mathrm{spin\ pairs}}}
                B_{\alpha\beta}
    \sum_{\substack{j=1,2,3\\\mathrm{adjoint\ colors}}}
                     \lambda_{\alpha j}(z)\lambda_{\beta j}(z).
                                                                    \tag{1}
$$
The coefficients are the same at every site by
Products §2 and Comparison §§1, 4. In particular
there is no profile derivative in (1). The letters
here are in field order. By Amplitudes (3), for
every $\delta>0$,
$$
            \sup_{z,i,\alpha}\|U_{i,\alpha}(z)\|
              +\max_{\alpha<\beta}|B_{\alpha\beta}|
                      \le C_\delta\exp(C_\delta y^\delta)           \tag{2}
$$
uniformly in the original links. We have kept
the same physical units, including all coupling
and slot factors in these coefficients.

Take a ternary cube $\mathcal C$ of side
$n=3^{\lfloor(\log_3 M)/2\rfloor}$ in microscopic
sites, rooted at zero. For a pair of its sites
use the last common vertex $v$, suffix lengths
$l_z,l_{z'}$ and transports $Q_{v,z},Q_{v,z'}$
of Source §4 within this cube. Set
$h_c=\lceil y^{4/3}\rceil$. For the unmarked
vacuum mean, denoted by $\langle\cdot\rangle_0$,
use the empty microscopic coefficient of Words
integrated with its original gauge weight and
divided by $\mathcal Z$. For each ordered pair
of spin labels put
$$
 \begin{split}
  J_{\alpha\beta}(z,z')&=
      U_{1,\alpha}(z)^T Q_{v,z}^T Q_{v,z'} U_{2,\beta}(z'),\\
  \kappa_{\alpha\beta}
    &=B_{\alpha\beta}
      -\frac{1}{3n^4}
       \sum_{\substack{z,z'\in\mathcal C\\\mathrm{ordered\ sites}\\
                       \max(l_z,l_{z'})<h_c}}
           \left\langle J_{\alpha\beta}(z,z')
                        -J_{\beta\alpha}(z,z')\right\rangle_0
                                     \qquad(\alpha<\beta).
 \end{split}                                                       \tag{3}
$$
The color pairing uses the real orthonormal adjoint
basis. No conjugate is taken on either row. There
are at most $C(1+h_c)^4$ allowed second sites per
first site. Thus the same upper bound as (2)
holds for $\kappa_{\alpha\beta}$ by positivity
and unit mass of the unmarked vacuum, using (2)
with a smaller exponent.

Reduce the equation sources to the least requested
width $u_0$ as in Joint §3. In a cell $o$ at this
width write $\xi_o$ for the sum of the corresponding
sources at the larger and equal widths transported
by the **transposes** of their measured connectors.
The actual equation shift at $z\in o$ is then
$$
         e(z)=a^{3/2} Q_{o,z}^T \psi_o,\qquad
         \psi_o=C^{-1}\xi_o .
$$
Here $Q_{o,z}$ transports to the corner of $o$ and
is spin blind, and $C$ is the charge matrix. For
the resulting polynomial on the measured links set
$$
 \mathcal L_N(W;\xi)=
 \sum_{\substack{o\\u_0\text{ cells}}}
      \left(\int_{o} f_1(x) f_2(x)\,d^4x\right)
     \sum_{\substack{\alpha<\beta\\\mathrm{spin\ pairs}}}
           \kappa_{\alpha\beta}
     \sum_{\substack{j=1,2,3\\\mathrm{adjoint\ colors}}}
                      \psi_{o,\alpha j}\psi_{o,\beta j}.             \tag{4}
$$
The integral uses the physical cell and the given
lifts. The common signs cancel on its diagonal.
If no equation is present this polynomial is zero.

Let $\nu^\varnothing_{s,N}$ be the actual
**unmarked** centered marginal on $A$ of Graph,
with all output slots. Our assertion, coefficientwise
in $\xi$, is
$$
 \boxed{\displaystyle
 \left\|\mathcal R_{s,N}(\xi)
       -\mathcal L_N(W;\xi)\big[(W_*H)\otimes
                         \nu^\varnothing_{s,N}\big]\right\|_{\rm TV}
                     \le C\exp(-c y^{1/5}\log y) .}                 \tag{5}
$$
Here $H$ is product probability Haar on the fine
fundamental links. In particular the residual
dependence on the auxiliary variables is through
their original unmarked measure. The fine links
in the **mean in (3)** use the interacting vacuum.

## 2. Projection on the common prefix and the remaining lengths

Use (2) of Joint with the shifted slots above.
The bilinear contributes exactly the right side
of (1) with $a^4$ in place of $a$ and with the
letters replaced by $\psi_o$ in each cell,
since the same two orthogonal transports cancel.
It is numerical on $W$ apart from the unmarked
measure. By Graph (1) on that measure we can
replace it by the product in (5) to every
positive power of $a$, using (2).

For the other term of Joint (2), after resolution
in the $u_0$ cells each ordered site pair carries
$a^4 f_1(az)f_2(az')$ with a minus sign. Its
coefficient, apart from the transports and those
weights, is bounded by (2) on the two clovers
and Retained (1) on the unmarked vector. The
clover stencils are fixed windows at the endpoints.
Use the same distance cutoff $D_*=\lceil y^6\rceil$
as in Source. Each available path costs any
prescribed power by Source §2 with the two
fixed excluded windows. For the configurations
with no available path the count of Joint §3
gives exponent at least two on two deletions,
since the two site weights now give four
powers in total. The other configurations
have both endpoints within $20D_*$. As in
Joint §5 one may retain all pairs with this
property up to these errors. When the cells
differ there are $C a^{-3}(1+y)^C$ choices,
and when either site is within $100D_*$ of
the prescribed walks or corners there are
$C a^{-1}(1+y)^C$. Their total contribution
is bounded by $C_\epsilon a^{1-\epsilon}$
for every $\epsilon>0$.

In the remaining part use the true tree inside
one $u_0$ cell. If either suffix has length at
least $D_*$, apply Source §2 to it, excluding
both clover windows. Its single adjoint mean is
zero. Otherwise the common initial path has
length greater than $D_*$. Its last $D_*$ bonds
give one Haar replacement for the common
rotation in the two occurrences. Excluding both
clover windows still leaves the choices in that
proof. For root colors $j,j'$ the average is
the original color metric $\delta_{jj'}$ times
$$
                     J_{\alpha\beta}(z,z')/3 .
$$
Indeed the two transports to the common vertex
occur on the two clover columns in this order.
The second adjoint moment leaves their real
bilinear product divided by three. The preceding
common rotation cancels out. Both spin factors
remain in their ordered product. Replacing
$\alpha,\beta$ by increasing order therefore
gives the difference in (3), with the **same**
ordered sites. Every pair with both lengths
below $D_*$ has distance less than $2D_*$,
so the omitted near-walk terms can again be
restored at their earlier cost.

The contracted gauge term is a singlet. As
in Source §4 apply Graph §3 to replace the
measured link law by its Haar image times the
remaining marginal on $A$. Each contracted
term is a bounded smooth insertion in a
microscopic window of radius $2D_*+C$ about
its first site, and the absolute sum of the
bounds is at most a fixed power of $1/a$.
Graph uses the larger stretch of length
$\lceil a^{-1/20}\rceil$ for this separate
replacement. Gauge invariance is used after
the contracted color sums. The connectors
in $\psi_o$ can be restored as bounded
multipliers on $W$ afterwards.

If now $h_c\le\max(l_z,l_{z'})<D_*$, use
Passage §§2–4 with the unmarked vector and
with the two clovers held in the complement.
For clarity, no $M$ in Passage (2) is
necessary on this vector. Use Probes (2)
with $j_U=0$ in (5) of Passage and Probes
(3) with $j_U=0$ in its (4). There are no
terms of type (3) there, since no physical
letters are present. Thus this gives
$C_{d,s} y^{-k/16} e^{-q S_N^{3/2}/2}$
for $k$ derivatives and $q$ events in that
proof. For the segment choice avoid the
two endpoint balls as in Passage §4, so a
selected link is never read by either clover.
Use (2) once outside the bound on the
conditional product. With $\delta=1/10$ the
cost after summing these ordered pairs is at most
$$
    C a^4 a^{-4}(1+y)^{24}
              \exp(C y^{1/10}) y^{-\lceil y^{1/5}\rceil/32}
                 \le C'\exp(-c y^{1/5}\log y).
$$
All estimates in this paragraph are on the
marginal with the measured products already
removed by the preceding use of Graph.

## 3. The short gauge insertion has only a scalar part in the limit

For a fixed cell and ordered spins consider the
function of the fine links
$$
       Y=a^4
        \sum_{\substack{z,z'\in o\\\mathrm{ordered\ sites}\\
                   \max(l_z,l_{z'})<h_c}}
                   f_1(az)f_2(az')J_{\alpha\beta}(z,z').
$$
Write $A_*$ for projection onto the retained
arguments. For every $\epsilon>0$ we claim
$$
    \left\| A_*(YT\,d\mu/\mathcal Z)
                  -\langle Y\rangle_0\,\nu^\varnothing_{s,N}
          \right\|_{\rm TV}
                         \le C_\epsilon a^{3-\epsilon}.             \tag{6}
$$
This is a signed comparison on the full output.
The separate terms may be larger than one.
To prove it introduce $Y$ with a single even
square-zero label. Use Cover (2) on that label
alone and keep the background unchanged.
There are no physical labels at this stage.
We detail the changes of input and final step.

The support is the two suffixes with the two
clovers and all incident reads. Its cover at
radius $b_N=\lceil(\log y)^2\rceil$ has size
at most $C(1+h_c/b_N)$. There are $C(1+h_c)^4$
choices of the second endpoint at fixed first
site. All positive order normalized derivatives
through order six in the second-moment norm of
Short §2 cost at most a fixed power of $1+h_c$
times the bound (2) twice. This follows by
distributing the derivatives among the compact
products with the clovers at their endpoints.
On a failed inspection use the value bound
with the same split and assignments as in
Short §2. There is no inverse field factor
per link of the walk. The clovers vanish at
identity. Even a constant extracted at the
first step can be left outside subsequent
steps using Marks (2).

In Cover §§2–3 put the initial slot count equal
to zero. Its estimates use upper bounds on
that count and apply to this gauge insertion:
the projection (6) there drops the slot term,
the real marginal still has modulus comparison
one and the rooted sums still have just one
distinguished occurrence. Later entries can
have slots from the background, with the
same send and contraction bounds of Cover.
In particular a long support need not be
replaced by a rectangular hull. For
$m=\lceil\log_2(2 y^{2/5})\rceil$ the bound at
$N-m$ after summing all anchors, including
extracted scalars, is therefore at most
$$
 C_\delta a^4 (d/a)^4 (1+y)^C
    \exp\{C_\delta y^\delta+C(1+y^{14/15})
                          +C(1+\log y)^2\}.
$$
This uses the order-$y^{-2/5}$ initial cover
weight and the first $m$ estimates of Cover §4.
Taking any fixed $\delta<1$, the result is at
most $C_\eta M^\eta$ for every $\eta>0$.

From $N-m$ down to $s$ the nonscalar recurrence
is linear in this label without any forcing
from other marked terms. Each total-root step
with the scalar extracted costs at most
$C_j L^{-3}$ by Local §2. For each $\eta>0$,
the product of the $C_j$ on that interval
costs at most $C_\eta M^\eta$ by the same
$C_j\le L^{1/j}$ choices as in Paired §3 and
the finite initial segment at bounded index.
Also $\log M_{N-m,N}=o(\log M)$ by Step (3)
and $m=O(1+\log y)$. Thus the remaining
entries at $s$ cost
$$
        C_\eta M^{2\eta}M_{s,N-m}^{-3}
                             \le C_\epsilon a^{3-\epsilon}
$$
by taking $\eta$ small. The common unmarked
absolute sums at $s$ are bounded in vacuum
units by Limits (1) at this fixed period.

All previously extracted scalars add to
a single number multiplying the exact
unmarked density, since the variable has
square zero. Take the empty output and
integrate the retained argument too. The
result is $\langle Y\rangle_0$, by unit mass
of the conditional draws and the empty
coefficient of the substitution. The same
operation on $\nu^\varnothing_{s,N}$ gives
one. Thus the difference of that number
from $\langle Y\rangle_0$ has the last
error bound. Restoring it costs a fixed
factor by Retained (1). This proves (6).

## 4. A single coefficient for every cell

The product of two test values in $Y$ may be
replaced in its vacuum mean by their product
at the first site. Indeed the two sites have
distance less than $2h_c$ on the same lift.
The error is at most
$$
             C_\delta a h_c(1+h_c)^4\exp(C_\delta y^\delta)
$$
by (2) and the mean value theorem, using the
probability vacuum on functions of the links.
Both clovers and all actual suffixes remain in
the mean.

The side $u_0/a$ is a power of three, divisible
by $n$ for sufficiently large $N$. Subdivide $o$
into aligned ternary subcubes of side $n$. If
two sites used in $Y$ are in different subcubes,
the first lies in a boundary layer of width
$2h_c$. The fraction of such first sites is
at most $C h_c/n$, by counting in each of the
four coordinate directions. With the same
second-site count the cost of omitting such
pairs is at most
$$
             C_\delta (h_c/n)(1+h_c)^4\exp(C_\delta y^\delta).
$$
Inside a single subcube the actual high digits
give the same prefix to its corner. The last
common vertex and the two remaining paths are
exactly those obtained by starting at that
corner. This includes an empty suffix and a
common prefix ending within a coordinate run.

Microscopic translation of a whole subcube
to $\mathcal C$ gives the same vacuum
expectation of $J_{\alpha\beta}$ for each pair
of relative positions. This uses the unmasked
clovers, the site-independent numerical maps
and the original unmarked change of variables
of Translations (3). The signed spin permutation
has determinant one and the color products have
the actual periodic lifts. No auxiliary history
is being translated in this argument. Replace
$f_1 f_2$ in each subcube by its average in
physical volume on that subcube. Its oscillation
costs $C an$ by the derivative bound. The
resulting error is at most
$C_\delta an(1+h_c)^4\exp(C_\delta y^\delta)$.
For every remaining pair, summing the weights
$a^4$ times the subcube averages over all such
subcubes gives exactly
$$
                      n^{-4}\int_o f_1(x)f_2(x)\,d^4x .
$$
Since $\sqrt M/3<n\le\sqrt M$, all three errors are
bounded by $C_\epsilon a^{1/2-\epsilon}$ on taking
$\delta<1$ fixed. In (1) replacing the single-site
sum with factor $a^4$ by the same cell integral
costs at most $C_\epsilon a^{1-\epsilon}$ by
the same derivative estimate on each microscopic
cell. Combining the signs in §2 and (6) now
gives (3)–(5).

In particular (5) and Joint (1) give an exact
criterion for agreement with the retained
prescription on this fixed-width equation
problem. For **all** profiles and equation
entries on the selected sequence at fixed
period, agreement holds if and only if
$$
               \lim_N\kappa_{\alpha\beta}=0
                   \qquad(\alpha<\beta) .                           \tag{7}
$$
For sufficiency use (4), boundedness of the
connector multipliers and the fixed variation
bound on the unmarked output. For necessity
take no ordinary or auxiliary letters, two
equation components in the same cell of the
least width and no gauge tilt. The elementary
polynomial has constant coefficient one and
no pure equation term. The unmarked output
has total empty mass one. Use profiles supported
in that cell with nonzero integral of their
product, take one common color and use the
invertible spin matrix $C$ to select the two
components of $\psi_o$ separately. The resulting
difference is just the indicated coefficient
times the nonzero integral, up to the vanishing
error. This also proves that each finite limiting
local term, if present, is determined by the
same tests.

The formula is local in the two profiles and has
no derivative of either. The criterion (7) uses
the stated original centering and the fixed pair
counterterm. It does not fix a free parameter by
setting the difference to zero. The bound after
(3) alone does not even imply boundedness as the
cutoff is removed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
