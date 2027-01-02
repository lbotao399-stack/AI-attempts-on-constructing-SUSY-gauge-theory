# Coincident fields on the interacting copy

## A prescription independent of spectator labels

Take the derivative representatives and physical conversion in
[the readings](marks.md). One elementary field of dimension
$\Delta_i$ has reference $r_{\Delta_i}$, the first level
with $J_s\ge\lceil\Delta_i\rceil$. For a nonempty set $I$
of fields put

$$
\begin{aligned}
 w_I&=4+\sum_{\substack{i\in I\\\mathrm{fields}}}(\Delta_i-4),\\
 r_I&=\min\left\{s:J_s\ge
  \max\left(|I|,5,4+\left\lceil\sum_{\substack{i\in I\\\mathrm{fields}}}
                 \max(0,\Delta_i-4)\right\rceil\right)\right\}
                            \quad (|I|\ge2).
\end{aligned}
$$

Each subset has reference at most that of $I$. In a list
of length $p$ through dimension $\Delta$ take
$D=\max(5,4+\lceil p\max(0,\Delta-4)\rceil)$ for the
external estimates. Use $D+1$ profile derivatives at each
position after moving total derivatives to the tests.
On the finitely many earlier levels only the available
link orders are needed. The external orders are retained.

Use the signed source exponential of [the two starts](marks.md)
with $T=N$ or $T=t<N$ above the references. Use
$\mathcal T_s,\mathcal U_s$ for the sum over the $R^4$
children of the two one-child maps of [the columns](columns.md).
Let $\mathcal N_s,\mathcal V_s$ be the remaining connected
terms of degrees at least two in the input array, respectively
for the array and the emitted number. For each connected term
average over its own incident marked parents, with equal
nonnegative shares. Keep each such parent, the parents of
all arguments and the old predicates by the exact replacement.
This does not change a term lacking the added labels.

For a singleton use the physical vector $v$ per unit volume
at $r=r_{\Delta_i}$ in component $(\Delta_i,0)$. Put at root $o$

$$
 G_s^o(\{i\})=a_r^4\mathcal D_s^o\mathcal L_{s,r}v\quad (s\ge r).
$$

The factor $M_{r,T}^{-4}$ gives $a_T^4$ after multiplication
by $a_r^4$. For $|I|\ge2$ solve after the proper subsets,
with $\bar w=w_I$. Start $Q_T=0$ and descend to $r_I$.
Then ascend from $v_{r_I}=0$ using the same coefficients,

$$
\begin{aligned}
 A_s&=\mathcal T_s Q_{s+1}+[\mathcal N_s(G_{s+1})]_I,\\
 z_s^o&=(\mathcal P\mathcal D_s^o)^{-1}\mathcal P A_s^o,\qquad
 Q_s^o=A_s^o-\mathcal D_s^o z_s^o,\\
 v_{s+1}^u&=R^{-4}\mathcal M_s^{-1}(v_s^o-z_s^o)
                         \quad (u\text{ over }o),\\
 G_s^o(I)&=Q_s^o+\mathcal D_s^o v_s^o .
\end{aligned}
$$

An empty reading space omits the coefficient terms. All
children have the same transported coordinates, hence their
lift images sum to $\mathcal D_s^o(v_s^o-z_s^o)$. This proves

$$
 G_s(I)=\mathcal T_sG_{s+1}(I)+[\mathcal N_s(G_{s+1})]_I,\qquad
 W_s(I)=\mathcal U_sG_{s+1}(I)+[\mathcal V_s(G_{s+1})]_I .
$$

Use these equations directly below each reference. At the
reference the multi-label field readings vanish. At $T$ the
counterterm is precisely a raw diagonal lift. Its coefficients
are the same in every root frame. Indeed $Q_T=0$ and the
proper subset inputs are translated copies inductively.
Reading on the lifted relative Taylor polynomials respects
translation of a site and its entire preimage tree. The odd
seam transition agrees with the parity of the external
list. Thus $z_s$ is common, $Q_s$ translates, and $v_s$
is common by the ascent. This proves the assertion without
assuming translation invariance of a particular offset of
a blocking row.

## Absolute connected estimate

Use the dual test norm inside the anchored absolute sums,
including the external source radii when appropriate.
At a prescribed parent the distinguished input has at most
$R^4$ choices. At a prescribed marked occurrence use just
that one. With the latter fixed, a second anchor hitting a
given site costs at most $C(1+b_{s+1})^4(1+n)^4$ positions.
The polynomial in $n$ and the direction and slot powers
of [the placement](marks.md) are paid by the cover reserve.
A hit on an extended path uses the spare path rate to sum
back to its endpoint. The derivative test product costs one.
The disjoint ordered lists of the source labels are distinct
even at coincident positions. Use the three-list matching
estimate on the original nonzero products, retaining the
target coordinate and list in every send. The resulting
positive majorant can now drop label incompatibilities.

For $q\ge2$ input types of nonzero rooted costs $d_i$,
multiply each by $c'_j/(q d_i(1+b_{s+1}+S_y)^{C'_j})$.
Choose the constants to place the absolute hits below
the geometric threshold in both expansions, the placement
and restoration, with output at most one. Use a spare
unit at each application. These are finitely many operations
with fixed powers, including the scalar extraction.
Removing the increases in the symmetric multilinear term
with its $1/q!$ costs at most

$$
 \frac{q^q}{q!}
 \big((1+b_{s+1}+S_y)^{C'_j}/c'_j\big)^q
 \prod_{\substack{1\le i\le q\\\mathrm{parts}}}d_i
 \le p_s^{q-1}\prod_{\substack{1\le i\le q\\\mathrm{parts}}}d_i .
$$

Use $q^q/q!\le e^q$ and $q\le2(q-1)$. The ordered subset
choices remain in the coefficient convolution. The bound
applies to a fixed list without smallness of its actual
coefficients. In the summed radius use the geometric sum
for $p_s\|G\|\le1/2$. At the physical start the per-flag
multiplicity bound for finite groups of labels is applied
before discarding incompatibilities. For the six and 24
lowest columns, the only bare terms with negative powers
of $t_N$ have at least one spin slot within fixed radius.
A simultaneous nonzero product cannot repeat an original
signed coordinate in the raw list. Within the enlarged
fixed stencil neighborhood of a failed site there are at
most $4d$ raw coordinates per site. Hence even for arbitrary
degree the additional log cost per such failure is at most
$C_d(1+\log x_N)$, by assigning the incident raw occurrences
their distinct coordinates **before** any incident contractions.
Pure numbers are outside this count.

## Downward and upward sums

At fixed $I$ for any $0<\epsilon\le1/10$ all defined quantities
$G_s(I),Q_s,z_s,v_s,W_s(I)$ have bounds

$$
 C_{\epsilon,I}H_s^{w_I-4+\epsilon},\qquad
 C_{\epsilon,I}H_s^{w_I-4+\epsilon}\omega_s
 \quad\text{for their changes at }s<t .
$$

Here $H_s=M_{0,s}$ and $\omega_s=M_{s,t-1}^{-1/20}$.
For a singleton this follows from the ordered inverse with
$\epsilon/2$, using the delays for the two endpoints.
For a partition use $\epsilon/(8p)$ on each proper part.
The powers $w_{I_l}-4$ add to $w_I-4$. The local constants,
including $R^{1/20}$ for telescoping one changed input,
cost at most $C H_s^{\epsilon/8}$ by
$x_s=x+B_g\log H_s$ and [the delays](step.md).
The forcing therefore costs at most
$C H_s^{w_I-4+\epsilon/4}$ with the further $\omega_s$ for
the difference. At $t-1$ take separate bounds.

On $Q_{s+1}$ use the zero test estimate times $R^4$,
then the finite reading projections. The multiplier in units
$H_s^{w_I-4+\epsilon/2}$, also allowing for a change, is
bounded by

$$
 C_jR^{w_I-\max(w_I+1,w_0)+\epsilon/2+1/20}
       \le C_j R^{-1+1/10+1/20}\le1/4 .
$$

Choose the ratios for this after the pre-ratio column bounds.
A changed projection on the unchanged input costs $C_j\omega_s$
times that input. Apply the undifferenced estimate first with
smaller exponent to absorb this local factor. Summing the
geometric series gives both bounds for $Q_s,z_s$ with
$\epsilon/2$. At a given site follow its ancestors. The ascent is

$$
 v_s=-\sum_{\substack{r_I\le i<s\\\mathrm{ancestor\ levels}}}
               \mathcal L_{s,i}z_i,\qquad
 \sum_{\substack{r_I\le i<s\\\mathrm{ancestor\ levels}}}
 M_{i,s}^{-\epsilon/4}\le(3^{\epsilon/4}-1)^{-1}.
$$

Use the ordered inverse with $\epsilon/4$ to obtain the second
sum after division by $H_s^{w_I-4+\epsilon/2}$. A changed
inverse has the same bound times $\omega_s$, and
$\omega_i\le\omega_s$. The terminal lift uses the remaining
allowance. The scalar follows by its full recursion using
the established bounds at smaller exponent. The finitely
many steps below a reference enlarge only the list constant.
There is no multiplication of arbitrary local constants
over the increasing-order tail.

## All scalar diagonals

Subtract the full emitted number on a singleton. Its linear
profile evaluations and derivatives remain on the starting
sites. Odd lists have zero scalar. On even lists with
$|I|\ge2$ use no subtraction for $w_I<0$. Otherwise on each
short lifted record subtract

$$
 W_s^{\rm loc}(\Phi)=W_s(\mathsf T_{w_I,z}\Phi)
$$

where $\mathsf T$ is the joint Taylor polynomial of total
degree $w_I$ at all positions equal to the central descendant
$z$ of the root. Odd ratios give a central site at every
finer lattice. Require the joined lifted hull to lie within
one eighth of a period about the root, otherwise set this
subtraction to zero. Use the prescribed spin transitions.
A common sheet change acts trivially on the even word.
Use identical criteria on aligned records in a difference.

For a smooth test supported in a fixed box $B$, in the
unit derivative seminorm the remainder at cover $n$ costs
$C_I(1+n)^{w_I+1}\rho_s^{w_I+1}$, by Taylor on the derivatives
up to that degree and the weighted bound on the rest.
An unavailable lift has $(1+n)\rho_s$ bounded below in
the chosen physical units. At most $C_B a_s^{-4}(1+n)^4$
roots have a contributing descendant or central point.
With spare cover, the bound at $\epsilon=1/20$ is therefore

$$
 C_{I,B}H_s^{4+w_I-4+1/20-(w_I+1)}b_s^{2(w_I+1)}
       \le C'_{I,B}H_s^{-9/10}.
$$

At negative even weight use $w_I+1/20\le-19/20$ instead.
For the two starts the total difference costs at most

$$
 C_{I,B}\left(
 \sum_{\substack{0\le s<t\\\mathrm{common\ levels}}}H_s^{-9/10}\omega_s+
 \sum_{\substack{s\ge t\\\mathrm{finer\ levels}}}H_s^{-9/10}\right)
 \le C'_{I,B}H_{t-1}^{-1/20}.
$$

This also applies when only levels at and above a prescribed
stop are kept. The complete initial exponent is the sum of
the starting $G_T$ minus all $W_s^{\rm loc}$ for $s<T$.
Read its exponential on the incoming ket. Thus every disjoint
partition of counterterms is included with the source sign.
The empty coefficient is unchanged. No subset has its own
normalization.

A multi-label term in the starting exponent puts the positions
on one diagonal with total derivative order plus field weight
at most $w_I$. It vanishes if the closed supports have empty
intersection. Thus the exponent separates for disjoint
groups, and pairwise separated profiles give exactly the
ordered product of singleton operators. In the measured
case shared records are still used on all overlaps. A connected
output meeting $m\ge2$ groups separated by $2\delta>0$
traverses at least $2\delta(m-1)$ in a tour of length at
most $C n b_s a_s$. At sufficiently fine levels the spare
cover buys $e^{-c_\delta(m-1)H_s^{19/20}}$. Indeed use four
output units and retain two, absorbing the linear multiplier
$C_jR$ and the fixed-list polynomial forcing in half the
gain. For the changed term telescope and absorb $R^{1/20}$
likewise. The number of groups here is fixed.

Finally the actual substitution widths in child sites
are bounded by $b_{l-1}$ after including them in the delay,
with the joint instruction range. The pulled-back radius
of a fixed measured stencil satisfies

$$
 C_I b_t a_t+
 \sum_{\substack{t<l\le N\\\mathrm{child\ steps}}} b_{l-1}a_l
       \le(C_I+1)b_t a_t .
$$

Use $b_{l+1}\le2b_l$ and $L_l\ge3$. This counts the actual
sampler, independently of analytic path expansions. At fixed
period its uncompensated operator for a word is bounded
by $C(V_t H_t^C)^C\le e^{C' V_t}$ with $V_t=n_t^4$,
by summing the full local numbers with spare cover, using
$V_s/V_t=M_{s,t}^{-4}$ and the bounded raw letters at the
start. A bound on the compensated scalar remainder alone
would not justify this operator estimate.
