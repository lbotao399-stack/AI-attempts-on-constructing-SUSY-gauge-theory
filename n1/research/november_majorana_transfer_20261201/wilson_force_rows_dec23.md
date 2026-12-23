# Differentiating the Wilson rows and their subtraction on physical edges

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D02 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC.
Use [the physical family and the lift](wilson_force_target_dec23.md).
Write $K$ for the original tested insertion before
Berezin integration, including the positive quadratic
equation-source subtraction in
[equation distributions (3)–(4)](wilson_equation_distributions_dec07.md),
blob **3e30c28545f76b2563ca8681e35fe39fafca7275**.
For a polynomial $Y$ write $H[Y]$ for its density in
the observed links $W$ with the weight $e^{-S}$ and
divisor $Z_1$. Use $P$ for a product of $r$ forces
from [lines (1)](wilson_force_lines_dec23.md),
allowing either part separately.
Let $\mathcal D=L_1\cdots L_m$ be any nonempty ordered
list of the lifts (1) of the target, with fixed unit
or smaller directions on observed positive edges.
Here $m$ labels the length only, distinct from the
mass argument of $D_W$. Then
$$
 \boxed{\displaystyle
     \mathcal A_s\big(H[P\,\mathcal D K]\big)
               \le C\beta^D b^{-\lceil r/2\rceil-1}
                                                   \|\Phi\|_\infty .} \tag{1}
$$
This estimate includes differentiation of the Wilson
equation inside its own contact subtraction.

## 1. Two link arguments in one Gaussian identity

Vary the links in $K$ to $U'$ with the links $U$
of the action and of $P$ held fixed. At any fixed
sites put $D=D_W(m;U)$ in the following calculation
only, $D'=D_W(m;U')$ and $\Delta=D'-D$.
Take $F'$ to be the transported equation covectors
before $D'$, and $G'$ the transported ordinary rows
together with the site rows of the force bilinears.
The latter are frozen. External link polynomials
and test weights are held outside this calculation.
Order the row slots with the force bilinears moved
past the others in even groups, keeping every
source-order sign. Use odd left sources $\xi$ for
the equations and $\eta$ for $G'$. With the same
charge-divided measure on both sides one has
$$
\begin{aligned}
 &e^{\xi^T F'D'C^{-1}F'^T\xi/2}
 \int e^{-\lambda^T CD\lambda/2+\xi^TF'D'\lambda+
                                  \eta^TG'\lambda}\,d_C\lambda\\
 &\quad =
 e^{-\xi^TF'C^{-1}G'^T\eta-\xi^TF'\Delta C^{-1}F'^T\xi/2}
 \int e^{-\lambda^T CD\lambda/2+\xi^TF'\Delta\lambda+
                                    \eta^TG'\lambda}\,d_C\lambda .
                                                                    \tag{2}
\end{aligned}
$$
Indeed $D'^TC=CD'$ and $D^TC=CD$. For invertible
$D$, the two matrix identities after completing
the negative-action square are
$$
 \begin{aligned}
 D'D^{-1}D'-D' &= \Delta+\Delta D^{-1}\Delta,\\
 D'D^{-1} &= 1+\Delta D^{-1}.
 \end{aligned}
$$
Both Gaussian expressions in (2) are undivided.
Apply the identities after adding the same scalar
shift to $D$ and $D'$ and continue the finite
polynomials back to zero shift. This proves (2)
at singular $D$ without any estimate on $D^{-1}$.
In field order the first mixed contact is positive
$F'C^{-1}G'^T$ as in lines §1. In particular the
same-site contraction of an equation with an
ordinary label has **no** $U'$ dependence, because
both use the same path and sign for every $U'$.

## 2. Bounds for differentiated factors

Apply the lifts in the primed argument of the whole
identity (2), then set $U'=U$. The $\Delta$ factors
must all be hit. On a grid edge the derivative of
the product $P_j$ of the first $j$ links satisfies
$$
              L_e(v)P_j=(j/b)vP_j .                                \tag{3}
$$
This follows by canceling the prefix at each of
the $j$ hits. All further derivatives keep the
fixed matrices in order and each uses a factor
$j/b$. For an inverse use the derivative of the
inverse product. A path going from its corner to
a site in its cell can use grid bonds only on
its first straight run, up to its first turn.
Formula (3) therefore gives bounded matrices
on the root slot for every differentiated carrier
path. On an individual bond $h_j$ each nonempty
derivative has an explicit factor $1/b$ from
the first hit, with a bounded number of additional
prefix matrix entries. The same is true for
adjoint links and inverse links. This includes
outer derivatives of the directions used by the
inner lifts.

Consequently a surviving $\Delta$ contributes
one bond chosen from $O(b)$ possibilities and
at least one $1/b$ factor. A term $\xi^T F'\Delta
\lambda$ fixes its equation site at one end,
leaving a row at the other, so its remaining
cost is $C b^{-3/2}$. A quadratic $\Delta$ term
in (2) fixes both equation sites at opposite
endpoints and has cost $C b^{-3}$. This counts
both orientations with their original coefficients.
Each derivative hitting a local clover leaf
forces its anchor within one lattice unit of
a grid bond, allowing $O(b)$ sites altogether
on the finite derivative list. The derivative
cost $C/b$ and site weight $a^2/g$ give at most
$C\sqrt\beta b^{-2}$ per such clover. For higher
derivatives use the gain only once per leaf
factor containing the hit, even when the same
bond is hit repeatedly.

After fixing these positions, put their paths and
the additional grid prefixes in the list of fixed
obstacles in lines §§2–3. A clover touching a grid
bond can have an off-grid carrier. Include this
**whole** path among the fixed sinks in the free
endpoint count. Its length is $O(b)$, the same
bound as for the other sinks, and its intersection
with any grid edge is at most one initial run.
Thus one still has the two-stretch test for isolated
forces outside the enlarged finite lists. The
foregoing $1/b$ costs were summed by absolute
values of the coefficients with each choice of
these obstacles held fixed.

### Ordered product rule

Here is the full assignment of derivatives at a fixed
coefficient of (2). Group each mixed ordinary contact
into a single constant **first**. Expand the remaining
matrix factors into entries, retaining these elementary
slots in order:

* a transported $F'$ for each equation meeting a
  frozen row, the single $F'$ of each residual
  equation, and both $F'$ slots in each quadratic
  $\Delta$ contact,
* each separate $\Delta$ entry, and the transported
  $G'$ of each residual ordinary field,
* one root rotation and the four individual link or
  inverse-link factors of each oriented term in each
  clover, using the reversed orientation for the
  inverse loop.

Everything else, including all frozen rows, is
independent of $U'$. Write $Y_1,\ldots,Y_u$ for
the listed slots in any such term. If there are
no slots the derivative is zero. With $L_J$ in the
original order on the positions in $J$ and
$L_\emptyset=1$, the rule is
$$
 L_1\cdots L_m(Y_1\cdots Y_u)=
 \sum_{\substack{\rho:\{1,\ldots,m\}\to\{1,\ldots,u\}\\
                   \text{assignments of derivative positions}}}
       (L_{\rho^{-1}(1)}Y_1)\cdots (L_{\rho^{-1}(u)}Y_u).
$$
Apply the rightmost derivation first. Inserting the
next position on the left of the assigned subword
gives the induction, without commuting any operators
or permuting odd factors. In particular the derivatives
of the variable coefficients of inner vector fields
are **inside** their subwords.

For a path with $j$ initial bonds of edge $e$ the
whole nonconstant part is $P_j$ followed by a
primed suffix with no grid bonds. In any of the
representations used, a subword of length $z$ on
$P_j$ gives $(j/b)^z$ times the product of the
infinitesimal matrices in reversed subword order
on the left of that represented prefix. On
$P_j^{-1}$ it gives $(-j/b)^z$ times their product
in subword order on the right. This follows by
successive uses of (3) in that representation.
Both vanish if a subword direction uses a different
edge. This treats the adjoint as a single
representation, so no independent powers are
charged for a common segment. For a single bond
use the innermost derivative first. Its matrix
is the infinitesimal matrix of
$\operatorname{Ad}_{P_{j-1}^{-1}}v$ on the left
of the bond divided by $b$, or the negative on the
right of the inverse divided by $b$. Every outer
hit expands on the displayed prefix, its inverse,
or the bond. The preceding prefix rule and
induction on subword length leave at least this
first $1/b$. At fixed $m$ the number of such
products and their coefficients are bounded by
constants independent of the bond and cutoff.

In the assignment sum a $\Delta$ with empty
preimage sets its whole term to zero at $U'=U$,
even if every adjoining $F'$ was hit. For nonempty
preimage the on-site term is absent and only the
differentiated oriented hops of §2 remain.
Additional hits on either neighboring transport
contribute bounded root matrices, with the same
fixed sites and no new choices. Thus the gains
of §2 multiply over the $\Delta$ slots. Likewise
any nonempty preimage on a leaf link constrains
that clover's anchor, independently of the root
slot's preimage. Choose just one such link per
affected clover for its count. Without any of
these gains, nonconstant slots can only be
transported equation rows paired to frozen force
rows, residual ordinary transports or clover
root rotations. These are the cases of §3.

## 3. The surviving carriers

Let $q,t$ count the equation contacts with the
frozen bilinears and the force positions touched,
respectively, as in lines §1. If $q>0$,
$$
 \left\lceil(r-t)/2\right\rceil+3q/2-\left\lceil r/2\right\rceil
                  \ge q-\tfrac12 .
$$
When $q=1$ and no $\Delta$ occurs, nonzero field
parity requires the remaining number of free
ordinary rows $l-k+q$ to be odd, hence at least
one. Its extra $1/2$ in lines (2) gives the full
gain of one in (1). With any $\Delta$ use §2
instead. For $q\ge2$ the inequality suffices.
These arguments allow a mixed contact to be
differentiated in its transported equation row
while its force partner is fixed.

Now take $q=0$. Any $\Delta$ or hit on a local
clover factor already gives (1). With neither,
every equation has an ordinary partner and
the number of remaining ordinary fields is
even. A positive number gains at least $b^{-1}$
by lines (2). A noncycle or a cycle of size at
least three among the remaining clover endpoints
also gains at least $b^{-1}$. It remains to check
only clover two-cycles and matched ordinary fields.
Keep the force position bound (3) of lines,
including **all** surviving components at odd
force degree.

Discard clover sites within a fixed large multiple
of $B=\lceil\beta^5\rceil$ of a cell face and
different cycles using the same spatial line,
by the extra power in
[force contacts §2](wilson_force_contacts_dec23.md).
For the remaining sites replace the long interior
vertical stretches in the insertion by independent
Haar matrices exactly as there. This works even
when a force is next to a clover's grid prefix,
since the vertical stretch used here is far from
every grid line. It works with the terminal Fourier
carriers and with the differentiated root matrices
of §2. A singleton is still zero. A pair on the
same vertical line has the very same spatial
prefix for both fields.

To see the cancellation for any order, carry
out the Haar average with the grid links in
the two inserted prefixes replaced by a **common**
primed array. The average is the inverse color
metric times the relative dot divided by three,
independent of that array. The product rule over
all hits on those two prefixes is therefore zero
after differentiation. The mixed equation contacts
already have this independence by (2). None of
the fixed forces was differentiated. In this
argument one takes the common set of position
exclusions for every term of the product rule.
Choose that set using only the sites, the original
prefix ends, the bonds in **all** clover leaves,
the grid endpoints, the distances to the cell
faces, and the close-cycle tests of lines §2.
No choice depends on which root receives a hit.
For a remaining pair write $R$ for the adjoint of
its spatial prefix and $R'$ for the same prefix
with its grid bonds primed. The two root slots
before averaging have the form $R' A Y_1,R' A Y_2$
where $A$ is the common fresh vertical rotation
and $Y_1,Y_2$ contain only the relative lines
and the insertions. Averaging gives the two-color
tensor $(Y_1\cdot Y_2)1/3$ because $R'R'^T=1$
in the orthonormal color basis for **every**
primed grid. Its ordered derivative is zero.
There are no hits on leaf links in this case
since the clovers are interior. Haar integration
commutes with the finite ordered derivative on
these smooth compact arguments. For any discarded
configuration the same bound applies to every
one of the finitely many product-rule terms.
The Haar replacement errors with derivatives are
negligible by lines §2 and (3) here. Thus the last
possible leading coefficient vanishes and (1)
follows.

## 4. Gauge equations and their transposes

Let $X_i$ be the left-multiplication derivative on
the observed argument of $L_i$, so
$L_i f(W)=(X_i f)(W)$ for a smooth terminal test
$f$. For a single direction Haar transposition gives
the exact density identity
$$
            H[(L_i S)K]=H[L_i K]-X_i H[K].                           \tag{4}
$$
It includes all row and subtraction terms, including
those meeting the differentiated hopping pair.
With an external multiplier $f$ one obtains
$\langle(L_iS)K f\rangle=\langle(L_i K) f\rangle+
\langle K X_i f\rangle$, with the original gauge
and fermion integration. With more forces multiply
$K$ by their product before applying (4). Thus
the second and higher variations of $S$ occur when
a derivative hits another force. In particular
discarding the Hessian of the action would lose
the leading term in force contacts (1).

For a word of $m$ ordered derivatives applied to
$e^{-S}$ alone, denote the density of
$(L_1\cdots L_m e^{-S})K$ with the same measures
and divisor by $H^{(m)}$. Keep $e^{-S}$ just once.
For a subset $J$ of the ordered list let $L_J$
and $X_J$ use the inherited order, with
$\operatorname{rev}J$ its reversal. Transposing
all derivatives and expanding on $K f$ gives
$$
 H^{(m)}
   =\sum_{\substack{J\subseteq\{1,\ldots,m\}\\
                       \text{positions on the insertion}}}
           (-1)^{|J|} X_{J^c}\,H[L_{\operatorname{rev}J} K] .        \tag{5}
$$
The sign is $(-1)^m$ from full transposition
times $(-1)^{m-|J|}$ from moving the test
derivatives back to a density. This proves
the formula without commuting any two lifts.

In the Fourier norm the derivative of a spin
matrix has operator norm at most $C(1+l)$ for
doubled spin $l$ and fixed unit direction, by
the symmetric tensor realization. Summing entries
can cost another factor $1+l$. Use $\mathcal A_{s+2m}$
on the right in (5). Terms with $J\ne\emptyset$
satisfy (1) with $r=0$. For $J=\emptyset$ and
$m>0$ the derivative kills the constant Fourier
coefficient. The remaining part of $H[K]$ costs
at most $C\beta^D b^{-1}\|\Phi\|_\infty$ by
[density (2)–(3)](wilson_magnetic_density_dec23.md)
since an ordinary surplus is even. Therefore
$$
       \mathcal A_s(H^{(m)})\le
                   C\beta^D b^{-1}\|\Phi\|_\infty,\qquad m>0 .      \tag{6}
$$
If instead the derivatives act on the entire
tagged density, only $X_1\cdots X_m H[K]$ remains,
with the same estimate. The terminal ratio bound
follows on division by $H_\emptyset$.

For example, setting $m=2$ gives
$H^{(2)}=H[((L_1S)(L_2S)-L_1L_2 S)K]$. The bound
(6) is on the original physical scale. It does
not by itself determine the coefficient on the
smaller scale $1/(b g^2)$. For the product of
unsubtracted forces that coefficient was obtained
separately in [force contacts (4)](wilson_force_contacts_dec23.md).
Equations (4)–(6) apply only to the specified
physical edges, the corresponding terminal tests
and the stated family of tags.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
