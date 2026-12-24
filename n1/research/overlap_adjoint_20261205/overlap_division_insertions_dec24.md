# The local linear spaces needed at a physical current and at its first collision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2
and C18. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Start from
[the elementary scope decision](overlap_division_scope_dec24.md)
through **d431d60a775700f57c7e7528bb914079e3442afa**.
The next problem is the physical power of the current.
We use the real fitted massless history, with the fixed
constants and delays of [components §1](overlap_occupied_components_dec24.md)
chosen for the additional estimates before selecting the
target. See [November §§126.1–2, pp. 1022–1036](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Here the adjoint representation admits a one-fermion
singlet with a curvature, and a same-charge two-fermion
singlet without curvature.

## 1. Actual letters and local contacts

The bare clover in [the current (1)](ward20_current_and_defect.md),
blob **b329e53892664337843c780a5750c964309e57af**,
uses $T_i=-\mathrm i\sigma_i/2$ for the three color
basis matrices, with the original Pauli matrices
$\sigma_i$. For an increasing plane $p$ it is
$$
   F_p(o)=\frac18\sum_{\substack{\square\ {\rm at}\ o\\
                        \mathrm{four\ oriented\ leaves\ of}\ p}}
                        (U_\square-U_\square^{-1}) .
$$
At identity, in logarithmic link coordinates, its
differential on a potential with constant curl is that
curl on $p$. Each oriented leaf gives twice the curl.
Use components in the indicated basis and the Euclidean
color pairing of the original current. Write $g$ in
the bare current only for $2/\sqrt{\beta_{\rm bare}}$.
The comparison fluctuation unit in components is
$y^{-1/2}$.

For a compactly supported smooth test $f$ in physical
coordinates, a basic spin component $\alpha$ and
microscopic site $o$ the bare summand of the current
in [the physical test §1](overlap_clover_current_dec23.md) is
$$
         a^{1/2} f(ao)\,(F_p(o)/g)\cdot\lambda_\alpha(o).           \tag{1}
$$
The spin matrices act on the indicated four slots
after this calculation. In particular the original
supercurrent uses $\gamma^{\rho\sigma}\gamma_\mu$
for $p=\rho\sigma$. The derivative stencil, coupling
and slot powers in (1) are fixed.

For rows $U$ multiplying $\lambda$ take the left
ordinary sources $\eta$ and equation rows $F$ with
their subtraction as in [joint (2)](overlap_division_joint_dec24.md).
Here $U$ stacks all ordinary **fine parts including
their multipliers**, and $F$ without a plane suffix
denotes the equation row matrix before $D$.
The ordinary slots of (1) can be chosen independently.
Before gauge integration the full polynomial equals
$$
   \exp\left(\xi^T F C^{-1} U^T\eta+
             \tfrac12\eta^T(N+U C^{-1}U^T)\eta\right)
                                         \Phi(\Psi;U^T\eta).        \tag{2}
$$
In (2) $N$ is just the birth matrix on the noisy
ordinary tags. The current has no birth. Equation (2)
is undivided, so it holds on every rank. The mixed
factor on a current is the original equation contact.
The fine contact in (2) pairs at the same site.
When using centered currents below, remove from
the exponential exactly the pairs incident on
the chosen centered tags, by multiplying by
their inverse exponential **at the same links**.
With an independent equation keep the original
mixed pair for an uncorrected reading, recording
the pair separately when it is subtracted.
This is also a prescription for converting
back to an ordinary field-order test, with the
sign $(-1)^{b(b-1)/2}$ on $b$ odd letters.
For a product of centered bilinears one may first
use separate ordinary letters in (2), remove all
their internal and mutual fine contacts, and
extract the prescribed ordered pairs. These are
the $X$ letters of [words (1)–(3)](overlap_occupied_words_dec24.md).
This fixes the microscopic meaning of each
further bilinear subtraction. Removing these
known contacts alone gives no estimate for
the centered current.

## 2. One site of the integrated expansion

At a specified root $o$ allow a linear change of the
regular exponent and of the exceptional packing, as
in [local §1](overlap_division_local_dec24.md), with
the same support, predicates, derivative and slot
weights. Use the sum over entries containing this
mark with cover weight $e^{n_{b(y)}(X)}$ as the norm
at input. Here $X$ in a cover denotes a support.
The slot weight is $h$. The derivative unit at level
$s$ is $t_s=\tau(x_s)$, the spacing $a_s=1/(n_0 L^s)$.
Thus $t_{s+1}=t$ and $t_s=t'$ on a step with
$y=x_{s+1}$, $x=x_s$. Use the same weighted norm
at output with $b(x)$ and the parent of $o$.
Short supports have $n_{b(y)}(X)<m_L$ on the
input lattice and the corresponding test there
at output. They lift about the assigned root,
including the spin signs on the legs. All slots
and links as a tensor are gauge invariant.
Take the parity of the fields to equal the
parity of the external mark. On odd marks use
independent **odd** source variables in source
order. Each term with its variables then has
even total parity.

At zero momentum the fine occupied projection
is $P_-$ by [bands (4)](overlap_occupied_bands_dec24.md),
blob **f7332454fb005e30cec2a97a8cb97eaced2631b5**.
The particle slots there are plus, the holes
minus. Use the spin basis of the original $X$,
thus $J_{\rm spin}$ times a plus creation column
and the minus removals. On short regular terms
take the following linear readings, summing their
values **at the assigned root**. For a slot at
another site use the signed lift relative to $o$,
with the constant zero-momentum test in the
indicated band. This is a Taylor reading on a
lift, not a new allowed thermal momentum.

* For an odd mark take the first derivative of
  its one-slot coefficient at identity, in the
  logarithmic direction $t_s$ times the unit-edge
  integrals of the radial potential for a constant
  curvature. For an antisymmetric constant color
  tensor $B_{\rho\mu}$ that potential is
  $(z-o)^\rho B_{\rho\mu}/2$ at the position $z$.
  Contract the single fermion slot with its
  constant test. Include $h$ in the reading.
  Denote the resulting array by $P_{7/2}$.
* For an even mark take the two-slot coefficient
  at identity on an ordered exterior pair of
  constant tests, including $h^2$. Denote it
  by $P_3$. Treat the scalar at identity
  separately as in local §2. It is required to
  vanish on each short input after extraction.

These are bounded readings with norm independent
of $L,h$ and the period. The affine potential
is bounded in the anchored direction unit
up to a fixed constant, and the slot counting
weight pays for both slot sums. At flat links
a single adjoint slot has zero coefficient,
by the absence of invariant vectors. Its first
derivative kills every lattice gradient on
the support, since the infinitesimal endpoint
actions multiply this zero. Thus the antisymmetric
curl exhausts the affine part. Its color map
is a scalar times the given color contraction
by irreducibility of the adjoint. The same
contraction exhausts two slots at flat links.
Their spin tensor after evaluation is alternating.
Consequently the full spaces used here have sizes
$$
                   6\cdot4=24,\qquad \binom42=6 .                  \tag{3}
$$
There is no projection onto only one spin-current
combination. Odd charge is $+1$ or $-1$, according
to the creation or removal. Of the six pair
directions four are neutral and two have charge
two modulo four. Products and linear maps below
respect these charges, allowing mixing within
each charge. No quotient by the field equations
has been taken.

At an intermediate scale the regular stencil
realizing a coordinate of $P_{7/2}$ is the
root clover divided by $h t_s$ times the
associated single formal slot, contracted in
color. Use the plus spin rotation specified
above. For $P_3$ use the ordered pair of formal
slots at the root contracted in color, divided
by $h^2$. The coordinates of the readings are
the coefficients of the color contraction,
so testing one matching color reads that
coefficient. Put the good test on the stencil
and its incident faces. Each column has norm
bounded by a fixed constant, also for the six
derivatives, since on this domain $F_p$ and
its tested positive derivatives cost $C t_s$.
Each prescribed reading equals its coordinate
vector by (1) and the zero-momentum projections.

At the **microscopic** level instead use the raw
$X$ slots on the left of the density, with no
mask on the clover. Formula (1) on centered
letters is $a^{1/2} f(ao)h t_N/g$ times this
raw column. A bilinear uses the two raw slots
with the same $h^{-2}$ as above. These factors
are retained when expressing a chosen normalized
column in the original fields. Use the third
list in [sites §2](overlap_division_sites_dec24.md)
for the raw slots. They anticommute including
between the odd and pair insertions. One can
split the unmasked clover into its regular
part and its complement. The latter has
value bound $C/(h t_N)$, meets a microscopic
flag in its finite support and keeps the full
word. At first integration the compulsory flag
gain of startup and components pays this cost,
including a fixed number of such marks on the
same support. More explicitly, for one mark
assign to the first incident failing site in a
fixed order, summing over its possible assigned
sets in the packing. There are a bounded number
of sites to test. The placed coefficient is
multiplied by the packing entry supplying that
site, with any other touched entry joined and
the remaining tests unchanged. It costs at most
$C_{L,h}(1+b)^C t_N^{-1} e^{-c S_{x_N}^2}$.
For products on this finite stencil, each
nonzero monomial has at most twelve raw slots
at its root. Each flagged site can meet only
a bounded number of such roots. Hence a fixed
power of $t_N^{-1}$ per supplying flag suffices,
paid by the original per-flag gain in startup
§4. Equal formal slots already give zero.
This includes the rank-changing terms of the
original measure.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
