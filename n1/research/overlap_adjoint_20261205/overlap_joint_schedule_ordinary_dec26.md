# Centered ordinary words on the full changing history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
The gauge law and all uses of November §§7–16 and
118 are those of Variation and Passage. We transfer
the geometric argument of Hybrid to fixed degrees
on this history. The microscopic ternary tree in
Joint stays fixed as a rule in fine units. Its levels
are distinct from the levels of Integration.

* [Variation (1) and §4](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Passage (1), (6)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Local (1)–(3)](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Integration §1](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Retained (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Profiles (2) and §§2–4](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Combined §2](overlap_division_combined_dec25.md)
  **6fbfd53078d21ae581c696f773d0260f59936f66**.
* [Hybrid §2](overlap_spectrum_hybrid_dec25.md)
  **2d4ef2eb175175fe914cc68da798f009c1262496**.
* [Joint (1)–(2)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Contacts §1](overlap_spectrum_contacts_dec25.md)
  **6b9c4d70be4cd2e6ff8b459dddc512e49795dd6f**.
* [Geometry §2](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Means §1](overlap_folded_means_dec24.md)
  **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
* [Family §1](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Tags §1](overlap_antiperiodic_tags_dec25.md)
  **fdafd97543cebdd16c0a437fedc72612c0d62d51**.

## 1. Signed reading and variation

Use the period $d$, retained level $t$, spacing
$a=a_N$, side $n=d/a$, coupling $y=x_N$, probability
kernels in $d\mu$ and vacuum $\mathcal Z$ of Variation.
Use the ordinary deterministic rows of Contacts §1
with the bounds there, including Joint (1), the
noiseless profiles and the unblocked and shrinking
tests of Family and Tags. Here deterministic refers
to the data prescribed on the paths and the rules
for the local columns. The transports and clover
arguments are evaluated at the original links.
The centered rows are $a^{1/2}v_i^T$ before evaluation
on the original letters. The extra noise will be
restored separately. For every fixed nonempty
list $I$ of $m$ such rows, we claim
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int\|T_{I,t}\|\,d\mu
                       \le C_{m,t,d}\,a^{m/2000}.}                  \tag{1}
$$
The constants include fixed profile bounds, fixed
path data and the local stencil bounds. The norm
retains **every** output coefficient. It allows
bounded measurable tests after the estimate.
For measured coordinates in fixed physical units
apply (1) after extracting their fixed row costs.
The empty list has bound $C_{t,d}$ by Variation (1).

First prove
$$
 \frac1{\mathcal Z}\left|\int
             \langle\xi_t,T_{I,t}\rangle\,d\mu\right|
                         \le C_{m,t,d}\,a^{m/2000},                 \tag{2}
$$
where $\xi_t$ is the complete-line row of Retained
with norm $2^{3V_t}$, $V_t$ the number of sites at
$t$. In this estimate there is no gauge spectator.
In particular one cannot take absolute values
before integrating the independent root rotations.

For (1) split each original row into chiralities.
On each list append partners on the same gauge
field as in Retained (1). The partner conjugates the
deterministic data with the fixed two-spin action.
All path transports, seam signs and auxiliary
columns are real and spin blind, and the local
functions remain equivariant with their bounds.
For each assignment $A$ of original labels,
$P_t(A)$ of Retained is nonnegative and its
integral is precisely the signed evaluation
on the $2|A|$ slots with the prescribed order
and complete-line signs. If $A$ is empty
bound it by $2^{3V_t}C_{t,d}$ in vacuum units.
Otherwise apply (2). In Retained (2) take the
square root of the product for $A$ and its
complement. Every summand thus gives the
power $a^{m/2000}$ and there are at most $4^m$
terms including chiralities. This proves the
reduction, with no rank condition.

## 2. Summing local rows before individual path coordinates

Write $j$ for the path count, including rays, and
$l=m-j$ for the count of Local ordinary rows.
At each ternary width $h\le n/32$ the site envelope
of Profiles (2), after removing $a^{1/2}$, has
counting square norm at most the sum of squared
root weights at that width. Indeed the cells are
disjoint and the square of $h^{-2}$ times the site
count is one. The number of widths is bounded by
$1+\log(n)/\log 3$, including the fine width.
Thus by Cauchy–Schwarz first in widths and then
in sites the sum of absolute site coefficients
per path row with its physical power is at most
$$
          C_d a^{-3/2}(1+\log n)^{1/2}.                            \tag{3}
$$
The same holds directly for rays of site weight
$a^{5/2}$ and for either extra path of Means §1.
All finite component costs are included.

For $j<m/8$ expand only the path coordinates,
using their absolute envelopes in (3). Leave
the local rows summed on the ket. Local (2)
with $j'=j$ and arbitrarily small fixed loss
$\eta>0$ bounds the integral against $\xi_t$ by
$$
 C_{\eta,m,t,d}(1+\log n)^{j/2}
                      a^{2l/5-3j/2-\eta},\qquad
        2l/5-3j/2\ge13m/80 .
$$
This suffices for (2). The sites need not be
distinct.

## 3. Summing roots and isolating a long passage

Suppose $j\ge m/8$. Expand widths and roots before
individual endpoint colors. Make independent gauge
rotations at the fine sites. On each step use the
induced transformation of the coarse sites and
repair data as in Combined §2. The step ratios can
differ since covariance is an identity of each
kernel. The common law on all histories is invariant
and the complete-line row at $t$ is invariant.
Equivariance removes the local rotations site by
site. The spin signs are scalars. Only the adjoint
actions on the data at the path roots remain.
In particular a root used just once gives zero by
Haar integration even when it lies on another path.
For fixed widths partition the labels according
to their roots. In a class of size $r\ge2$, sum
the product of absolute weights over its root by
Hölder with exponents $r$ and use the counting
square bounds. A fixed anchor can have weight
one there and zero elsewhere. Dropping inequalities
between classes, this costs at most $m^m$ in all
for unit budgets. The fixed extra profiles on their
cells can use weights $a^2h^2$ per occupied corner,
with bounded counting norm at fixed $d$.

Now sum positions as expectations over independent
uniform points $z_i$ in their boxes of side $h_i$
in fine units. These are counting variables only.
For a tree or extra path the factor outside this
expectation, after root weights, is $a^{1/2}h_i^2$.
For a ray or local column take a box of side
between $c/a$ and $C_d/a$ in fine units, subdividing
into finitely many boxes if necessary, and set
the profile to zero off its support. The factor
is $a^{1/2}h_i^2(ah_i)^2$, with the additional
polynomial envelope in $1+y$ on local columns.
Use boxes no wider than one period. For the ray
keep its actual anchor and lift. The rounded
coordinate paths of Geometry §2 are monotone
on that lift, as are the grid paths. Each has
coordinate spans at most half a period with the
stated lift margins.

Call a path large for $h_i\ge a^{-1/8}$ and put
$D_*=\lceil a^{-1/20}\rceil$. Suppose one large
path has at least $10D_*$ bonds and its endpoint
is farther than $10D_*$ from all other paths and
local sites. Between $D_*$ and $2D_*$ steps back
it traverses each bond once, at maximum distance
at least $D_*/4$ from its endpoint up to the two
end bonds. All other sites and paths are at
distance at least $8D_*$ there. Every fixed local
stencil misses this stretch for large cutoff.
Use Passage (6) on the signed integral with the
adjoint on this path, $u=m$ in its segment choice.
The remaining multipliers after dividing by
their envelopes read no selected bond. The
complete-line norm is fixed at $t,d$. Including
the site factors, the resulting estimate is
at most
$$
     C_{m,t,d} (1+y)^{C_m}
                            a^{8m-3m/2}.                           \tag{4}
$$
Fixed numerical exponents can depend on the
prescribed local bounds. The sum of absolute
weights after the cancellation and all width
counts only changes the polynomial in (4).

## 4. Configurations without the passage

For every large path record either length below
$10D_*$, proximity of its endpoint to a local
site, or proximity to a different path, with
threshold $10D_*$. The first two tests each cost
at most $C(D_*/h_i)^4$ for the uniform point at
$i$ when the target is fixed. For a path target
this cost is at most
$$
       C(D_*/h_i)^3\le C' a^{9/40}.
$$
In fact the target path in the enlarged box has
length at most $C h_i$ on any lift by coordinate
monotonicity. Only a bounded number of lifts
meet it. Covering its pieces by $C(1+h_i/D_*)$
balls gives the bound. For each choice of records
draw arrows from the tested labels to the chosen
other labels, with a terminal test for short
length. Delete one arrow per directed cycle.
Each cycle has length at least two. Integrate
first at vertices with no incoming edge. At
least half the large paths give the indicated
costs, including terminal tests. If there are
at least $m/16$ large paths the union therefore
has probability at most $C_m a^{9m/(40\cdot32)}$.

On all configurations use Variation (1) with
no events and the evaluation norm. At fixed
positions use absolute values of all bounded
functions. For the periodic distances $d_i$
of that estimate take $p=3/2-\varepsilon$,
$\varepsilon=10^{-9}$ and $s=6/5$. We have
$$
 \left(\mathbb E
       \prod_{\substack{i\in I\\\mathrm{slots}}}
                              d_i^{-ps}\right)^{1/s}
       \le C_{m,t,d}
          \prod_{\substack{i\in I\\\mathrm{slots}}} h_i^{-p}.      \tag{5}
$$
For the cap in Profiles (7) use
$M_{t,N}^{-ps}\le(d/a_t)^{ps}h_i^{-ps}$.
Every other choice points to a different slot,
with kernel $(1+d(z_i,z_k))^{-ps}$ for periodic
maximum distance $d(z_i,z_k)$. Uniform shell
sums to $h_i$ and the bound outside it give
$C h_i^{-ps}$ per leaf. On a cycle take the
trace of the product of edge kernels on the
box probability spaces. Each Hilbert–Schmidt
norm costs $C h_i^{-ps}$ by the shell sum for
$2ps<4$. The trace is bounded by their product
since there are at least two edges. This proves
(5), also with repeated site values.

For a large width or a local box we have
$a^{1/2}h_i^{2-p}\le C_d a^{-\varepsilon}$.
For every path below the threshold the bound
is $a^{1/2-(2-p)/8}\le a^{2/5}$. If at least
$m/16$ paths are large, Hölder with (5) takes
the sixth root of the probability bound. The
gain is $a^{9m/7680}$. Otherwise at least $m/16$
paths are below the threshold and already give
$a^{m/40}$. Thus in this case without a passage
the signed reading is bounded in vacuum units by
$$
   C_{m,t,d}(1+y)^{C_m}
                   a^{(9/7680-\varepsilon)m}.
$$
Here $y=x+(11/(3\pi^2))\log(a_0/a)$ so the
count of all ternary widths and the local
envelopes fit in the polynomial. Since
$9/7680-\varepsilon>1/2000$, this estimate
and (4) give (2). The reduction in §1 gives (1).
This result concerns fixed degrees of the
summed original words including singular strata.
It gives no variation bound after resolving
individual spectral components or at an
unbounded retained level.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
