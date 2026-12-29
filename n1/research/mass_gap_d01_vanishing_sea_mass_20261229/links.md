# The link cancellation with a restricted distance estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

Use [Start](start.md), $0\le m\le a\rho$, at a fixed plateau.
We need
[Passage (2)–(9)](../overlap_adjoint_20261205/overlap_joint_schedule_passage_dec26.md)
for the unscaled massive vectors $T^m_{I,s}$,
divisor $\mathcal Z_m$ and positive majorant $\nu_m$ of
[Source §3](source.md). In (8)–(9) the second, exterior-vector
estimate is an inequality using the majorant. We verify the changes
below. There is an important restriction in Passage (2). We only
use distance gains up to $y$ in lattice units. The corresponding
massless estimate
[Variation (1)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
out to order $1/a$ is **not** being extended.

## 1. The scalar produced by a single probe

Write $\epsilon=10^{-9}$, $\lambda=3-\epsilon$ and
$\alpha=3-2\epsilon$. Take the two rows of Passage (1).
For the extra positions in either row take the lengths of
Variation (4) with $L^{l_i}\le y$, and take $l_i=0$ on
the original coordinates and events. The paired estimates
needed after Source (5) are on one color-summed signed
microscopic bilinear for each distinct forced coordinate,
and on the actual event labels. The latter use the same
smooth majorants, in both paired factors, with no additional
derivative on a hard choice.

Use [Analytic (3)](analytic.md) and the additional radii
$y^{-\epsilon} L^{\alpha\min(r,l_i)}$ after $r$ steps,
with the event multiplier $\exp(2 S_N^{3/2})$ of Variation §3.
At any step measurements with at least one of these probes
use the cost at the distinguished probe summed over all
other anchors. Variation (3) still gives multiplier
$L^{-\lambda}$, including the scalar of the step at the
**incoming** radii. Indeed the only new terms at fixed
probe order are those with mass increments. The linear
estimate applies to the same even singlets with their
short constants extracted. For nonlinear terms add the hit
bound $P_N\rho$ of Analytic (3) to the hit of the other
probes. In the proof of Passage (2) the sum at a parent
before the cover sum is bounded by $C y^{-4\epsilon/5}$.
This uses at most one bounded group for $L^r<cH$ and
$C y^{2+\alpha}(cH)^{-\lambda}$ for the extra positions
at larger scales in the first row. The cover sum costs
$C(1+b_N)^4$. The two hits together therefore fit the
$y^{-\epsilon/2}$ allowance after delay, with room to
spare. The raw list includes all mass insertions before
the independent overcount. The multiplicity at a failed
site is still bounded by the number of raw coordinates
there. The event gains are assigned exactly as in
Variation §2. One prescribed seed is charged only once.

For an increment with at least two probe labels, the
change to the final radii for extracted scalars uses
Variation (6) unchanged. Every such support contains the
projected probe positions, and mass positions can only
enlarge it. The single-probe case needs another argument.
A single forced bilinear with no mass still gives no scalar
by charge. With a mass it **can** give one. Restrict to
entries with exactly this one probe, since a second probe
cannot disappear into that occurrence. In the weighted
cost at the current radius let $B_r^+$ denote the part
also carrying positive mass degree. At step $r$ before
increasing the radius, its linear cost is at most
$C_J L^{-3} B_{r-1}^+$. In any nonlinear term there is
a pure mass input, as the probe occurs only once.
Its cost is at most
$$
   P_N\rho\ y^{-4\epsilon/5}
       L^{\alpha\min(r-1,l_i)-\lambda(r-1)}
$$
by the distinguished-root bound and Analytic (3).
At the raw start the same bound applies to the nonlinear
term, with $B_0^+=0$. Absorb the fixed constants by a
polynomial and use $C_J L^{-3}\le L^{-\lambda}/2$.
After the one-step radius increase this gives by induction
$$
 B_r^+\le P_N\rho\ y^{-4\epsilon/5}
                    L^{\alpha\min(r,l_i)-\lambda r}.               \tag{1}
$$
The estimate includes the new scalar. Even if we now
charge **all** its missing radius growth, the extra price
is at most $y^\alpha$, paid by $\rho$ in (1).
An isolated event has no radius growth. This proves
the induction and summability of Variation (5) with
a fixed factor on the total extracted scalars. In
particular no change in the powers for a large number of
groups is needed. At the end the exponential price per
probe is bounded by a numerical constant. The separate
factor depending on $s,d$ occurs only at the final
evaluation of Analytic §3.

With $n$ coordinates total and $q$ events as in Passage,
remove the radii and apply Source (5), retaining the same
lengths on both sublists. This proves
$$
 [\mathbf 1_{\mathcal B}\|T^m_{I,s}\|]_m
   \le C_{s,d} e^{-q S_N^{3/2}}
               \prod_{i=1}^n C y^{\epsilon/2}L^{-\alpha l_i/2}.      \tag{2}
$$
For the nonsparse error bound use zero lengths and reduce
all probe radii by $1/(1+n)$, with events omitted.
Variation (3) again applies, since the mass hit is
independent of $n$. Removing the radii gives
$C_{s,d}\exp\{C(1+n)\log(2+n+y)\}$ as in Passage (3).
This last bound uses no separation at all.

## 2. Differentiating the true polynomial

For clarity, the first-column derivative is taken at
fixed output as in Variation §5. The composed columns,
their derivatives and seam signs are unchanged.
The majorant on the exterior multiplication from a
differentiated column still costs $C_{s,d}a^{9/5}$.
For the bare ket one may first differentiate the **physical**
centered coefficients of Source (1), using the ordinary
massive Berezin exponent and the mass-independent contact.
Return to unscaled coefficients by multiplying by
$(1-m)^{-1/2}$ per slot. For the error terms at most
$n+2k+12V_s$ slots are needed with $k$ derivatives.
The fixed output price is bounded and the cost per extra
letter is bounded. The coefficients on a new raw letter
use the same fine contact rule in scaled coordinates.
All new derivatives of the bare matrix are $(1-m)$ times
the old ones, since $m$ is link independent.

In [Bonds (5)–(7)](../overlap_adjoint_20261205/overlap_division_bonds_dec24.md)
keep the original free truncation $G_R$ with
$R=\lceil y^{1/32}\rceil$. Use the equation $D_m$ and
$$
       1-G_R D_m=(1-G_R D)-m G_R(1-D).
$$
The added absolute row sum is at most $C m R$ by
the truncated row bound and exponential locality.
Beyond $H$ it still has the exponential tail, since
the input to $1-D$ is supported within $R/2$.
The trace of the free equation hit is still zero,
by the traceless color generator multiplied by the
number $1-m$. Two equations in different boxes
contract through $D_m C^{-1}$, with the same
exponential bound there. Ordered contact signs are
those of Bonds §4 at positive mass. This proves
all the changes to the local reduction, including
a chart on which an equation hits a retained slot.

Apply (2) at the two remaining separated positions
of a surviving pair, using the largest $l_i$ with
$K b_N L^{l_i}\le R/16$ as in Passage §2, and zero
length on the other new coordinates. These uses
all satisfy the cap $L^{l_i}\le y$. For bad boxes
use the assigned flag estimate and for contour and
equation tails use the nonsparse bound above.
The price in Passage §2 acquires just the extra
$C y^{2\epsilon}m R$ and fixed constants per
derivative. The strict power margins in that
section, in particular $\alpha/32-2\epsilon>1/16$,
give the same $y^{-1/16}$ per derivative after
delay, with the reserve for (5) there. The two
group ranges of Passage (1) leave the same
exponential tail estimate. This proves its (4)
for $T^m_{I,s}$.

## 3. Consequences

The independent conditional integrations of Passage
§3 are those of the **gauge** density at fixed output.
No fermionic factor belongs in these conditional
probabilities. All dependence of $U_m\Psi$ on the
selected bonds is in the polynomial just estimated.
Thus for each segment the mean, derivative and failure
prices sum to at most
$$
 y^{-1/8}+C_J' y^{-1/16}
           +C_J' \lceil C_1\beta\log\beta\rceil e^{-S_N^{3/2}/2}
 \le y^{-1/32}.
$$
The term with a failed segment keeps its tested
complementary data. No chosen bond is read twice.
We obtain the following consequences of Passage
§§3–5.

1. For a monotone stretch of length
   $D_*=\lceil a^{-1/20}\rceil$ away from the word
   sites, one nontrivial matrix traversal against
   the signed integral of the vector, with other
   bounded data independent of the selected bonds,
   costs at most $C_{s,d,n,j} y^{n\epsilon/2}a^{8j}$
   for fixed $n$ original coordinates and any fixed
   positive integer $j$. Use
   $\lceil400j\log(1/a)/\log y\rceil$ segments in
   the first group range.
2. For a straight traversal of length at least
   $h_*=\lceil y(\log y)^{3/2}\rceil$, the product
   and its complementary data on the unmarked
   vector have error $C_{A,s,d}y^{-A}$ in variation
   from product Haar and the same complementary
   marginal, for any fixed $A$. The reserved bonds
   for Fourier inversion are allowed by the
   second group range. All derivatives of the
   gauge chart are the old ones, and derivatives
   on the ket use §2. This holds also on $\nu_m$
   by the fixed linear reading in Source (5).
3. For the path part of an equation
   $e=a^{-1/2}v^TC^{-1}B^T$, one has
   $\int\|e\|^2 d\nu_m\le C_{s,d} a^{17/5}$.
   Indeed use the first result with no word sites
   and the complete-line evaluation for the
   distant endpoints of Passage (8). Near endpoints
   use the uniform bound on $\nu_m$ and the same
   column sum $C_{s,d}a^{12/5}$. Independent root
   rotations preserve $\nu_m$ since $U_m$ is
   gauge invariant. The square budgets and width
   count of Passage (9) now give the claim.
   By Source (5) and Cauchy–Schwarz the integrated
   norm of $(e\zeta)T^m_s$ is at most $C_{s,d}a^{3/2}$.

We next use the first consequence on **two** ordinary
arguments. The long-distance bound of Variation (1)
on individual unscaled coordinates will not be needed.
