# A signed bound at every fixed number of Wilson breaking insertions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.
Use [the original law, periods and masses](wilson_repeated_target_dec23.md)
and [the finite prescription (1)–(5)](wilson_repeated_prescription_dec23.md).

## 1. The resulting distribution

Let $H_{B^r}$ be the prescribed density of $r\ge1$ complete
breakings in the presence of the full list of spectators
specified there. Set $M=32d'+8Q+32r+40$. Use the
[weighted terminal norm and vacuum](wilson_joint_current_target_dec23.md).
At every fixed order, uniformly on the signed mass interval,
$$
 \boxed{\begin{aligned}
  &\mathcal A_s(H_{B^r})+\mathcal A_s(H_{B^r}/H_\emptyset)\\
  &\hspace{12mm}\le C\left(g^r\mathbf1_{\{k=Q+3r\}}
                      +a\beta^D\right)\|\Phi\|_{C^M}.
 \end{aligned}}                                                     \tag{1}
$$
Here $C,D$ are independent of the cutoff, mass and test on
the specified ball. All these coefficients tend to zero,
with no restriction to separated test support.
At $k=Q+3r$ the leading coefficient after division by $g^r$
is given in §4. In particular it can be nonzero. The bound
of [the original two-breaking measurement (2)](wilson_repeated_pole_dec23.md)
shows why one cannot simply retain all the uncorrected
products in (1).

## 2. Reduction to connected positions

First resolve the equation contacts exactly on the original
undivided coefficients. Then apply
[polynomial (3), §§2–3](wilson_current_products_polynomial_dec23.md).
Every other factor in a breaking is a fixed local polynomial
with at most polynomial cost in $\beta$. The masks and test
operations are deterministic at fixed positions. Thus that
replacement applies, including to terms with earlier selected
polynomial pairs, to any fixed inverse power of $N$ after
the position sums and all the displayed physical powers.
Sum the high and exterior terminal modes by the same reference.
Use the unexpanded polynomial norm bounds for the remaining
modes except during a selected strip comparison. No sign
assumption is made at negative bare masses.

Use (5) of the prescription for a fixed full assignment
$\Pi$ and the final residual graph $G$. Any loop at a
spectator vertex gives zero. The following alternatives
cover every remaining slot.

* At a spectator with $l$ intervertex edges after the
  assignment and curvature count $s=0,1$, the weight
  with all assigned equations is $a^{4-3l/2-2s}g^{-s}$.
  An ordinary site has one slot and $s=0$. If $l=0$,
  coincident transports cancel by adjoint invariance, with
  the remaining curvature rotated into the common frame
  when $s=1$. These give a free $a^4$ sum or a moving clover
  with weight $a^2/g$, respectively.
* At a breaking let $q$ count equations and $l$ intervertex
  edges. Then $q+l=1$ or $3$. In the former case this
  includes the cubic with a surviving internal pair. The
  power is
  $$
              -\tfrac12+\tfrac32 q
                =4-\tfrac32l-\tfrac32(3-q-l).
  $$
  Thus at most three powers are lost relative to the
  undecorated vertex. In particular a two-hit breaking
  always has an edge to another vertex.

Choose the positions of all nontrivial components of $G$
first. In the notation of prescription (1), let $z'$ be
the number of actual spectator clovers in the component,
$z'\le z$. Allow one independent position at cost
$Ca^{-4}$. Every other site has a polynomial number of
choices by the ranges of the matched slots and the local
coefficient ranges. Since the sum of $l$ in the component
is $2e$, its net exponent is at least
$$
                 4(t-1)-3e-2z'-3h'=-j+2(z-z') .                  \tag{2}
$$
At $j\ge-1$ the centered Taylor remainder supplies $j+2$
powers of $a$ by its integral form, apart from powers of
$\beta$. For $j<-1$ the exponent in (2) is already at
least two. Hence **each** nontrivial component gains two
powers. This also handles an ordinary pair and a component
of several breakings with internal propagators. All paths
at these chosen positions and their assigned sites are
now fixed paths. A marked equation of a one-hit breaking
in such a component still uses a test argument distinct
from its anchor.

Every other breaking has $q=3$ or $q=1$. Choose the anchors
of the former first, with a weight $a^4$ each, and include
their three paths as fixed paths. Every choice of offsets
at them still costs only powers of $\beta$. A breaking with
one hit contributes a single moving adjoint at the equation
site of weight $a$ since $-1/2+3/2=1$. That site fixes its
anchor up to a polynomial number of choices. A possible
internal pair remains in the estimate. The other moving
adjoints are the explicit and fully assigned spectator
clovers with weight $a^2$ apart from the coupling. There are
no extra independent equation positions.

## 3. Simultaneous collisions of the one-hit factors

Apply [the integrated endpoint estimates (1)–(2)](wilson_repeated_endpoints_dec23.md)
with all fixed paths just selected. An unattached singleton
is negligible in the original integral. In a component of
moving marks let $s'$ count one-hit factors and $n$ clovers.
The position exponent with $w=s'+2n$ is at least $w$ when
attached, and $w-4$ otherwise. Marked equations on already
chosen components count as fixed endpoints. A moving group
joined to any of these fixed marks in the graph of $M_\Pi$
is therefore attached. On all such groups bound their joint
test operations just by a fixed derivative norm. Each
attached group gains at least one power. Fixed marks alone
need no gain. The local contractions and paths in this
count are retained inside the **same** gauge integral.

An unattached group is a whole component of $M_\Pi$ since
it cannot join a fixed mark. It has at least two members.
If $s'=0$ then $w\ge4$ with equality just for a clover
pair. That pair costs zero powers and uses no Taylor
subtraction. It can be retained beside any of the other
groups, with at most a polynomial cost. A larger pure
clover group gains at least two powers. For $s'>0$ and
$w\ge5$, one power already remains. In the last case
$s'>0$ and $w\le4$, (3) of the prescription gives a Taylor remainder
of order $5-w$ on positions of diameter at most $C a P$.
Consequently
$$
                  (w-4)+(5-w)=1 .                                 \tag{3}
$$
For example two one-hit vertices without any clover have
cost $a^{-2}$ before the degree-two jet. A simultaneous
collision of three such vertices requires its own degree-one
jet. Equations (2) and (3) use disjoint variables, even for
a one-hit breaking in a component of field pairs. Disjoint
remainders multiply by iterating their integral formulas.

This proves the $Ca\beta^D$ bound whenever there is a
nontrivial residual component or any one-hit breaking.
The same bound includes all attached clover groups and
unattached groups larger than pairs. Up to these errors
therefore each spectator slot is assigned, every breaking
has three equations and $k=Q+3r$. For $k>Q+3r$ no full
assignment exists. At $k=Q+3r$ the surviving expression
after (5) has no field edges or breaking marks. All
permutations at the three slots of each breaking occur
with the original exterior signs. Any change from the
exact unlocalized expression at this step obeys §2.

The sum of the used $j+2$ on disjoint components is bounded
by $3(Q+3r)/2+4d'+3r$. The sum of additional Taylor orders
in (3) is at most $3d'$. All restrictions to common
arguments use the chain rule. The chosen $M$ also pays
for the last quadratures and the component estimates used
below. Constants can depend on fixed orders, supports,
tensors and terminal test class.

## 4. The fully assigned tensor

Regroup by the equation partners of all spectator gluino
slots, with their exterior signs. On an ordinary contact or
an undecorated singlet, perform the free $a^4$ quadrature
with the corresponding inverse color metric or invariant
tensor. At a decorated singlet contract the equation colors
into its tensor, leaving the one clover in that frame.
This uses the original mixed $+C^{-1}$ in spin order.
Those spectator assignments can be moved out as whole
pairs with the same sign for every remaining permutation.
With all $3r$ remaining equations in their induced order
the rest is exactly the case $l=c=0$ of
[the saturated current theorem (1)](wilson_equation_current_limit_dec23.md),
blob **4adab53da42925ae99ab75b0c9407d87dec06c30**,
with the new and explicit clovers. The zero-edge reduction
in §2 is exact in this case because the only terms used
are the original Wilson cubic coefficients without any
remaining fermion contractions. The equation identity
may be applied directly without the polynomial replacement.

For clarity the alternating sum uses the sign of the
ordered pairs or, with all equations first,
$(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ for the bijection
$\pi$ onto all field slots. Use the tensor
[of (6) at $\mu=0$](wilson_equation_current_tensor_dec23.md)
at each breaking. Identify the three equation arguments
with its anchor. Pair the remaining clovers with inverse
color metric and $K_1(p,q)$, identifying each pair of
positions and taking zero for odd clover degree. Integrate
one physical four-volume per independent contact, breaking
anchor and clover pair. Take product probability Haar
on the observed edges. The saturated theorem gives this
limit in $\mathcal A_s$ for $g^{-r}H_{B^r}$, including
uniformity for the remaining tests. The spectator free
quadratures cost $Ca$ in mesh error after taking the
uniform estimate, since all the restrictions have bounded
derivatives and the support is fixed. For a single triple
in the indicated spin frame the cited theorem gives $-2$
on a unit diagonal test with the mixed charge undone.
The same description applies to the ratio by the vacuum
bound of [density §4](wilson_magnetic_density_dec23.md).
This proves (1) in the last sector without multiplying
$g^r$ by a growing power of $\beta$.

All weights and the original signed denominator are those
of the target. Neither the critical gluino mass nor an
interacting massless hierarchy is identified by (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
