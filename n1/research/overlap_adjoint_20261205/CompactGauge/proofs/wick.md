# Short-distance matching of the simple jets

## The linear law with all conditional noise

Use the [interior levels](short.md), with $T=q+2K$ solely
for the comparison below. The insertion at the moving physical
stop remains that of [the joint limit](source_limit.md).
For each block take its own $Y=\sqrt{\beta_q}\log U$ in the
Wilson metric. At each level of $[q-K,T]$ use
$$
 d_1(d_1^* H_s d_1+d_0d_0^*)^{-1}d_1^*
$$
for the flat curl, with $H_s$ the actual classical curvature
metric. In the joint linear action of
[the elimination](tangent.md), conditional on $B_c$ the fine
field is $\mathsf A_s B_c+Z$, with stationary linear lift
$\mathsf A_s$ and independent noise of the full fixed-output
slice covariance. Eliminating the fine variable gives the
displayed coarse law by the stationary Hessian. Eliminating
the root values at fixed transverse input gives the fine law.
All curl multipliers are bounded, permitting removal of the
cut. At fixed $B_c$ a tree change is the addition of a gradient
vanishing in potential at the roots. It preserves the action,
the curls and the constant volume ratio. The full linear predictor
uses the average over base sites and axis orders. Thus the
conditional curl law at this order is independent of the tag.

For spin let $\Pi_s$ be the [flat projection](history.md),
$X_{s,N}$ its graph over plus and
$M_s^0=\binom{1}{X_{s,N}}P_+$. On regular slots the contraction
has matrix $M_s^0-\Pi_s$. Write $M$ for the
[oblique matrix](frame.md) at wave zero, $E_h,E_p$ for the
two open end maps, with their range projections included.
Applying the two-slot substitution against the filled plus bra
and cancelling the common flat scalar gives
$$
 M_{s+1}^0-\Pi_{s+1}
   =(M-\Pi_{s+1})+E_h(M_s^0-\Pi_s)E_p^* .
$$
Indeed the initial empty projection for the contraction
of a creator followed by removal is $\Pi_{s+1}$, and the
occupied projection for the two remaining slots is $\Pi_s$.
The formula holds on the auxiliary antiperiodic meshes and
passes by the integrable pole estimate. Exterior minors give
the higher pairing law with its permutation signs. Denote the
joint conditional linear map by $\mathcal E_s$. A Wick
polynomial, formed by summing over disjoint pairs with the
negative full contractions, is carried to the Wick polynomial
of the open images. Each internal step pairing cancels that
part of the original subtraction. Both the $Z$ noise and
$M-\Pi_{s+1}$ are essential for this cancellation.

In the kinetic orthonormal coordinates of [the action](finite.md)
the potential covariance of $Y$ at nonzero separation $x$
is $2l/(4\pi^2 |x|^2)$ on each orthogonal color and direction,
since the inverse Wilson form is $2l$ times the inverse kinetic
form. Use its curl at both ends. The centered formal slot
has kernel $\slashed x C^{-1}/(\pi^2|x|^4)$, by Fourier
inversion of $-2i\slashed p C^{-1}/|p|^2$.
The **field-order** spin kernel has the negative sign by
[the word conversion](halves.md). These are the slot units
of the readings. A physical linear $\lambda/(\sqrt2 a^{3/2})$
uses the additional $1/\sqrt2$ at each end as in
[the elementary normalization](block.md). Keep the separate
[Maxwell normalization](free.md) on the center.
Different simple blocks have zero cross covariance.

Near zero the curl multiplier minus its continuum principal
part has derivatives of order $m$ bounded by $C'_j|p|^{1-m}$
by the analytic metric $H_s(0)=1$. For spin the bound is
$C'_j|p|^{-m}$ by the graph formula and analyticity of $\Pi_s$.
Each centered difference multiplies by $i\sin p_\mu$.
On a dyadic shell of radius $v$ a remainder of order $\nu$
with $u$ differences has inverse transform bounded by
$$
 C'_j v^{4+\nu+u}(1+v|x|)^{-6-\nu-u}.
$$
Rescale to a unit annulus and integrate by parts on a largest
component of $x$. Sum towards zero and apply the same argument
to the omitted continuum tail. At $|x|\ge1$ the curl error
is $C'_j|x|^{-5-u}$ and the spin error $C'_j|x|^{-4-u}$.

## Polynomial comparison on a finite window

Use the [interior comparison §§4–6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
with [the finite-box and degree corrections §§1–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md).
Here are the norm and error details for the present integration.
At a root keep the sites of all labels projected to that level.
In an axial polynomial $P(I)$ use independent non-tree coordinates
of $Y$ and formal ordered regular slots, with
$$
 \deg P(I)\le d(I)=
 \sum_{\substack{i\in I\\\mathrm{labels}}}\lfloor 2w_i/3\rfloor,
 \qquad m_0=\lfloor 2k\bar w/3\rfloor .
$$
A linear map preserves this budget and joining on a partition
adds its separate budgets before any pairs are removed. Constants
are extracted separately. Use the total absolute coefficient
sum $\|P\|_\lambda$ including all roots with weight
$\exp(\lambda(D+\sum_{\xi}|\xi|))$ where $D$ is the greatest
label distance to the root and $\xi$ are displacements of all
slots. Keep the copy at each slot. Denote the covariantized
form by $\mathcal C P$ here. Resolve an axial link by sorting
its path to the base into at most $C(1+|\xi|)$ curls, replace
each by $\sqrt{\beta_q}\log U_{\mathsf p}$ and transport all
arguments to the root. Use [the signed mask replacement](marks.md)
on the base ball and added paths. Their cover is bounded by
$C'_j(1+(D+\sum_\xi|\xi|)/b_s)$, so the total actual cost
is at most $P_q^C\|P\|_\lambda$ in the fixed derivative orders.

Let $U(P)$ have weight $\prod_\xi(1+|\xi|)$ in place of
the exponential. On these forms
$$
 U(P)\le P_q^C|\mathcal C P|_1+
                    P_q^C e^{-c'_j b_s}\|P\|_\lambda .               \tag{1}
$$
On the common retained box differentiate at identity in the
independent axial links and read the formal letter coefficients
before acting on the ket. The linear strips recover every
non-tree coordinate. Higher orders subtract the already
recovered lower coefficients. This is a finite triangular
operation costing fixed powers of the box size and normalization.
The same estimate holds with fixed additional powers of
displacements. The omitted paths and slots consume half the
exponential rate. No inversion of a spin band or differentiation
of an exceptional value is involved.

In source order define $P_s$ and the new constant $c_s^0$ by
$$
 \sum_{\substack{I\ne\varnothing\\\mathrm{sublists}}}
    (c_s^0(I)+P_s(I))\eta_I
 =\log\mathcal E_s\exp\left(
 \sum_{\substack{I\ne\varnothing\\\mathrm{sublists}}}
                    P_{s+1}(I)\eta_I\right).
$$
Use the incident root shares also on joined terms. Let
$2\lambda_0$ be a common kernel rate in parent units for
the window. Choose $\lambda=\lambda_0/(2(m_0+1))$ and
$L\ge4(m_0+1)$. In a connected graph follow a simple
path through the inputs to each outgoing slot and the
farthest label. With $\Sigma$ the sum of incoming distances
and $l'$ the total kernel lengths, their exponent costs at most
$\lambda(m_0+1)(\Sigma/L+l')+C\le\lambda\Sigma/4+\lambda_0 l'/2+C$.
Sum on a spanning tree, using the spare rates for the path
powers. If the actual inputs are $\mathcal C P_{s+1}(B)+R_{s+1}(B)$
put $p_B=\|P_{s+1}(B)\|_\lambda$, $r_B=|R_{s+1}(B)|_1$.
For actual numbers $c_s$ before singleton subtraction,
$$
\begin{aligned}
 \|P_s(I)\|_\lambda+|c_s^0(I)|
   &\le C'_j\sum_{\substack{\pi\\\mathrm{partitions\ of}\ I}}
                         \prod_{B\in\pi}p_B,\\
 |R_s(I)|_1+|c_s(I)-c_s^0(I)|
 &\le P_q^C\sum_{\substack{\pi\\\mathrm{partitions\ of}\ I}}
 \left(\prod_{B\in\pi}(p_B+r_B)-(1-t_q)\prod_{B\in\pi}p_B\right).
\end{aligned}                                                     \tag{2}
$$
Use the maximum $t_q$ over simple copies on the error line.
For a distinguished remainder use the [connected bound](collisions.md)
summed over anchors. Otherwise discard distances above $b_s$
with their exponential. Under the two tree sums scale the
unmarked entries by $\sqrt{x_{s+1}}/p_s$ and each prescribed
entry by its reciprocal norm divided by a delayed polynomial,
with enough room to sum geometrically. Restore one unmarked
entry, a wave difference, or a forced hit. Each costs at most
$P_q^C x_q^{-1/2}$ after paying for the other prescribed entries.
There is a separate copy choice per incidence and a fixed
number of incidences involving the list. The unmarked tree
sums already include all color and copy choices.

What remains is the joint conditional moment of the marks
on their enlarged arguments before the logarithm. Retain all
crossing rows there. A connected component reads a ball of
radius $C'_j b_s$. The linear scaled curl is
$d_1\mathsf A_s Y'+d_1Z$, keeping all the noise. The change
of the square-root coefficient from one is at most $P_q^C/x_q$
by [the fitted increments](fit.md) over $3K$ steps.
A higher stationary term, link commutator or changed transport
has two small link factors before multiplication by
$\sqrt{\beta_q}$, or one such factor multiplying a retained
scaled field. Even with direction replacements these cost
$P_q^C t_q(1+|Z|)^C$ after scaling. Use the differentiated
inverse between its two decaying factors for a covariance
change. The change of its guards costs $P_q^C e^{-c'_j b_s}$
and of its background $P_q^C t_q$. Apply the same difference
identity to both open ends and the rectangular contraction.

Removing the interior cutoff costs
$P_q^C\exp[-c'_jS_{x_s}^2/(1+b_s)^{C'_j}]$, below $t_q$
after delay. For a changed lift or missing line take the
weighted tail on a tree edge or its supremum on a closing
edge. Reattaching masks uses the forced terms already
counted. The leading conditional moments are tree independent
by the first section, so every extra tag cumulant pays at
least one of the preceding errors. This proves (2).

## An invertible finite comparison

At $T$ take the good compact stencils of [the readings](marks.md)
in the regular list. Replace $t_T^{-1}$ on a curvature by
$\sqrt{\beta_q}$ of that copy and omit $h_T^{-1}$ on each
letter. Use the negative flat contractions of their linear
parts, summing disjoint pairs with the permutation signs
and keeping the actual stencils in the remaining slots.
Omit the constant. Multiply the result on a weight $w$ input
at $o$ by $M_{q,T}^{w-4} f^{(q)}(a_To)$. The regular list
avoids inserting an extra projection contact at this
comparison start. Call the integrated arrays $A'_s$.
For a single $v\in V_w$ determine $e_q(v)$ before evaluating
profiles, with tildes for columns started at $T$, by
$$
 \mathcal P\widetilde{\mathcal D}_q B_q e_q(v)=\mathcal P A'_q .
$$
Extend this to $E_q$ on the enlarged space by using the same
change on each differentiated profile in units of $a_q$.
For $n_i$ curvatures and $k_i$ spinors in copy $i$ we have
$$
\begin{aligned}
 \|E_q\|+\|E_q^{-1}\|&\le P_q^C,\\
 e_q(v)&=\kappa_q v+O(\epsilon_q^2)|v|,
 &\kappa_q&=\prod_{\substack{i\\\mathrm{simple\ copies}}}
           (t_{q,i}\sqrt{\beta_{q,i}})^{n_i}h_{q,i}^{k_i}
\end{aligned}                                                      \tag{3}
$$
on the second line for $w<6$ even or $w<13/2$ odd.

To prove these bounds, the initial discrepancy between the
stencil and its covariantized flat polynomial costs
$P_q^C L^{CK} t_q$ by the signed clover expansion, including
the extra $t_T$ for a higher-curvature block of the triangular
inverse. Applying (2) for $3K$ steps costs
$P_q^{CK}L^{CK}$ for the flat forms and this times $t_q$ for
the errors. Induct with the original number of labels as
additive degree on partitions. The log of the latter bound
is at most $C Z_q^9-\frac12\log x_q\le-\frac14\log x_q$
for large $q$. The estimate also holds on the polynomial
profile tests through $w$, using spare exponential moments.

For a singleton the flat answer modulo constants is the Wick
ordering of the all-open image $F'_s$. Compare it to the
compact linearized representative $B'_s$ with the same
$M_{q,s}^{w-4}$ and level units. On every polynomial test
of weight $w'$ the open image has leading factor $L^{-w'}$
plus strictly lower degrees by the vanishing aliases of
[the column calculation](columns.md). A lower weight gives
zero, the constant at $w$ gives (3) with $s$ units and
$\beta_q$ fixed. For the actual finite test defect
$d_s=\mathcal P\mathcal C(F'_s-B'_s)$ this gives
$$
 M_{q,s}^{4-w}|d_s|\le
 \delta_q=P_q^{CK}L^{CK}(t_q+e^{-c'_j b_{q-K}}).
$$
Indeed the only discrepancies are nonlinear readings with
the additional link factor or omitted long paths. The bound
includes the powers for profile conversion.

For the open image use **exact** zeros. On the compact
linearized stencils times profile monomials the reading
matrix before the error is the triangular matrix of
[the diagonal inverse](columns.md), with inverse cost $P_q^C$.
The error times this inverse has norm below $1/2$.
Invert by a Neumann series to obtain an actual right inverse
$\mathcal R_s$ of $\mathcal P\mathcal C$. Put
$\widehat B_s=B'_s+\mathcal R_s d_s$ and $Q_s=F'_s-\widehat B_s$.
Then $\mathcal P\mathcal C Q_s=0$. Use the open part of the
one-child estimate in the array norm of the covariantized
form. Its proof is the same difference and gradient argument
without contractions, with the lift error just bounded.
The compact terms at adjacent levels cost $P_q^C$ in their
units and the corrections at most $P_q^C L^C\delta_q$.
With the $L^4$ choices counted,
$$
 \frac{\|Q_s\|}{M_{q,s}^{w-4}}\le
 \frac{C_j}{L}\frac{\|Q_{s+1}\|}{M_{q,s+1}^{w-4}}+P_q^C.
$$
Thus $F'_q$ costs $P_q^C$. In its Wick ordering an axial
covariance costs $C'_j(1+|\xi|)(1+|\xi'|)$ by the curl strips.
Each slot is used at most once. Apply (1) with the fixed
extra displacement powers, keeping the tail
$P_q^{CK+C}L^{CK} e^{-c'_j b_{q-K}}$ below $\epsilon_q^3$.

At the same weight only a contraction can lower the constituent
count in the flat computation. It removes two. To see this
also in the projection, apply (2) to the compact singleton
columns **before** their normalization. The resulting flat
matrices preserve the filtration by maximum count, as do their
triangular inverses. For the latter use the inverse difference
identity on the actual matrices, with error at most
$P_q^{CK}L^{CK}t_q$ on increasing constants. Therefore the
leading coefficient is $\kappa_q$ up to a triangular matrix
strictly lowering count or field weight and the small errors.
The diagonal and reciprocal cost at most $P_q^C$ and the
strict triangular part has bounded nilpotence order. Invert
first the triangular part, then the small perturbation.
Below four constituents a contraction leaves a constant or a
forbidden invariant single adjoint. The first four-constituent
weights are $6,13/2$ in the two parities. This proves (3),
including the three-letter tensors in type $A$.

## The result for the physical hierarchy

At both ordered limits select the finite matrices of (3)
simultaneously with the reference matrices. Write $\Phi(v;f)$
for the Wick polynomial of the linear jets in this note with
the stated profile. For every fixed separated list,
$$
 \left|\omega_\infty\!\left(\prod_i O^{[q]}
       (e_q(v_i);f_i^{(q)})\right)-
        \left\langle\prod_i\Phi(v_i;f_i)\right\rangle_0\right|
 \le\epsilon_q\prod_i |v_i|\|f_i\|_{C^R}.                            \tag{4}
$$
For the sector statement use the same units and the empty
multiplier in [the small-box estimate](short.md).

Indeed on $q\le s<T$ replacing the single columns by those
started at $T$ costs $P_q^C M_{q,s}^{c_w} M_{s,T}^{-1/20}$
by the two-start estimate, with $L^{1/20}$ absorbed.
Decompose $A'_s=\widetilde{\mathcal D}_s v_s+Q'_s$
with zero readings on $Q'_s$ through $w$. The projection of
the image of $Q'_{s+1}$ has coordinates $z_s$.
Dividing by $M_{q,s}^{w-4}$ the inherited factor on the
remainder is $C_j/L\le L^{-1+.01}$. The initial cost at
$T$ in its units is $P_q^C$, so
$$
\begin{aligned}
 \|Q'_s\|+|z_s|&\le P_q^C M_{q,s}^{w-4} M_{s,T}^{-.99},\\
 v_s&=\widetilde{\mathcal L}_{s,q} B_q e_q(v)-
 \sum_{\substack{q\le i<s\\\mathrm{steps}}}
                    \widetilde{\mathcal L}_{s,i}z_i .
\end{aligned}
$$
A geometric sum bounds the additional difference from the
restart by $P_q^C M_{q,s}^{c_w}M_{s,T}^{-.9}$. The same
bounds hold on profile balls, in total norm with the root
count of (1) in [the separated estimate](short.md).
For multiple marks above $q+K$ use that estimate's exponential
tail, including the sum of numbers. Between $q+K_0$ and $q+K$
each differenced singleton gains $L^{-K/20}$ up to $P_q^C$.
The spare separation exponential absorbs all other factors
in a product. Downward induction and induction in list size
give this gain for a multiple difference as well. On the
remaining finite window and below $q$ use the total bounds
of that estimate with the same gain. Thus the sum of the
multiple numbers changes by at most $P_q^C L^{-K/20}$.

Evaluate the comparison by (2) down to $q-K$. The remaining
lower numbers cost $P_q^C L^{-2.9K}$. By flat composition the
connected coefficient at $T$ equals the integrated flat
numbers plus the connected evaluations of the remaining
forms. For the latter (1) applied to $\mathcal C P=A'-R$
gives at $q-K$
$$
 U(P)\le P_q^C(L^{-2.9K}+\epsilon_q^3)
       +P_q^{CK+C}L^{CK} e^{-c'_j b_{q-K}} .
$$
These weights pay the terminal contractions. Hence this
contribution costs at most $C\epsilon_q^2$.

At $T$ the mesh in scaled units is $\ell=L^{-2K}$.
Each Wick stencil has factor $\ell^{4-w_i}$ per site.
Only cross contractions remain on the separated profiles.
For a line of combined differentiated dimension $\Delta$
the kernel estimate of the first section gives
$$
 |\ell^{-\Delta}K_T(X/\ell)-K_0(X)|
             \le C'_j\ell |X|^{-\Delta-1},\qquad |X|\ge\delta_1 .
$$
This is absolute, also at a zero matrix entry. Each clover or
difference stencil has its principal symbol up to
$O(\ell+P_q^C t_q)$ after scaling. Telescope the products and
take the compact Riemann sums, with error $C P_q^C\ell$
uniformly in the center. The omitted constants cannot affect
a multiple connected coefficient. Singleton means are already
controlled by (2) of [the small box](short.md).
That partition formula leaves a total error at most
$P_q^C(H_q^{-14/5}+L^{-K/20}+\epsilon_q^2)\le\epsilon_q$.
Derivatives on a profile commute with this estimate in
the indicated units. This proves (4) on the actual columns.
It gives a leading comparison only. In particular
$\epsilon_q\sqrt{x_q}$ tends to infinity.
