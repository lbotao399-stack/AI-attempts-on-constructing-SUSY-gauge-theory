# Longer chains and tree tails in the simultaneous cubic contact sum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **c39759e0eb7bb72e81b526037492e26dd45146b7**.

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

* [Count (2)–(5)](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Projection §§1,5–6](overlap_cubic_projection_dec28.md)
  **4c37fdd332e5340d13ac04b75fa64ee323406e7e**.
* [Orbit (1)–(3)](overlap_cubic_orbit_dec28.md)
  **b17b16feab336ea2023bc5fdf9f78f0fa0f3100e**.
* [Rows (2)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Action (2)–(7)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Cuts §§1–3](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Averages §§2–3](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Gauge §§2–3](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Odd (7)–(8)](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Line (2)–(6)](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Columns (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Conditional §§1–3](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Bonds §§2–5](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving §§2–3](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Hits §§2–3](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Triple (2)–(5)](overlap_ward_contact_triple_dec28.md)
  **dda31d028e02d17063eff537620e3fdbbe68ce2a**.
* [Mesh (3)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Substitution §§1–2](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Groups §§2–3](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.

## 1. Which terms require the longer argument

Use exactly the reduction of Projection §1 after the one common
exterior Haar integration. Keep the sites of all scalar pairs and
gauge windows fixed. There are $p$ two-hit occurrences and $r-p$
three-hit occurrences, $r\ge1$, at fixed positive physical distances
from one another and from the supports of all remaining physical
rows $U$. The latter are in the class of Rows §1, including the
clover currents on the prescribed tests. Use $a=a_N$, $M=m_N$,
$m_s=a_0/a_s$, $H_s=M/m_s$, $L_s=m_s/m_{s-1}$, $y=x_N$,
$V_N=(d/a)^4$ at fixed period $d$ and observing level $t$.
Set $H=\lceil\sqrt y\rceil$, $h_c=\lceil y^{4/3}\rceil$,
$D_*=\lceil y^6\rceil$.

Retain the part with a chain longer than $H$ at a hit occurrence,
or, with all these chains through $H$, at least one tree tail of
length at least $h_c$. Write $\nu_{\rm long}$ for the sum of these
terms with the actual root coefficients and site weights. Then

$$
           \boxed{\|\nu_{\rm long}\|_{\rm TV}
                      \le C\exp(-c y^{1/20}).}                     \tag{1}
$$

Variation is on the observations of Projection, including the
full output. The proof also allows fixed powers of $1+y$ in the
absolute budgets in this part. It needs the fixed physical support
gaps for the rows. No gap is required between an unhit physical
row and the smaller gauge windows.

Use a tuple $u$ of the $r$ hit roots with fixed relative offsets
inside each group, including the offset to the one centered
coordinate if present. The sum on any prescribed subset of these
tuples has divisor $V_N^r$. Denote the list of the $p$ remaining
coordinates with the induced order by $I(u)$. Empty groups retain
their translation variable. Coefficients with norm at most one can
be held outside the integral at each placement. In particular
there is no smoothness requirement on the dependence of the
exterior Haar reading on $u$. We need the factor $M^{-3p/2}$
in addition to small errors since the absolute grouped site prices
of Count (2) after summation cost $C M^{3p/2}$. The powers of
$1+y$ just allowed and the summable kernel bounds are understood
separately.

## 2. Releasing the other physical rows

Keep the hit terms as bounded singlet windows of radius $C D_*$
after dividing out the grouped absolute prices of Hits and Triple.
This is a bound on the entries of grouped kernels. For example,
no absolute sum of a series of ungrouped Wilson paths is used.
Include the smaller gauge windows at their fixed sites. Use
Rows §§2–3 with $r_0$ the first level with
$m_{r_0}\ge\exp(y^{1/100})$. Each hit support lies at distance
at least $c m_s$ in level-$s$ units from the other physical
supports at every tested level $s\ge r_0$. Ancestor errors and
every polynomial inspection radius are smaller than half this
margin eventually. Thus the first eligibility data of those rows
can be chosen **independently** of $u$, even for the slightly
enlarged supports in Orbit. The tests of failures are kept on
the actual history. The expansion Rows (3) is numerical in the
choices of inspected sites and levels, before those tests are
evaluated.

Use the replacements of Rows §3 on each tuple. Their errors
are in variation after integration to $t$, at most $C e^{-y^2}$
per tuple, with the harmless truncation costs there. A fixed
power of $M$ pays for enumerating all placements in this error
bound. Each regular action is the actual pure increment with
its projected generators acting on the ket at the cut. Hence
the action, including its coefficients, depends on its own
ancestor and fields there. It does not depend on the hit sites.
In particular the action of a successful group does not use a
kernel multiplied by the indicator that its individual fine
roots avoid the hit sites.

Fix a monomial for each success. Use $s,k_s,n_s$ for the level,
degree and cover size of each action, even at repeated levels,
and $h_s,C_0$ for the weights in Cuts. With $\mathcal S$ the
sum of $S_i^{3/2}$ over one demand per failed level, omitting
success levels as in Rows §4, Orbit (1) on these monomials gives

$$
 C M^{-3p/2} e^{C y^{1/100}-2\mathcal S}
 \prod_{\mathrm{actions}}
       e^{C_0 n_s} h_s^{k_s} 2^{-k_s}
                  (m_{r_0}/m_s)^{7/5}.                            \tag{2}
$$

Here the sum of absolute integrals over the allowed translations
has already been taken with divisor $V_N^r$. One may include
the bounded multipliers of the windows by their pointwise norms.
Each action is odd, including each individual monomial. A final
failed or never eligible leaf is a separated bounded fine block
of odd degree at $N$ with its fixed-position price of Rows §4.
Use the centered version of Orbit (1) on such leaves. Every
demand ball is disjoint from the translated regions with a
positive physical margin. The pure actions and the chosen
inspection data are the same on the whole summation set. This
verifies the extra hypotheses in Orbit, including in the case
that another window is close to a leaf.

Paying for all coefficients by Action (2) with its cover reserve
and Rows §4 gives, before the descendant count,

$$
 C M^{-3p/2} e^{C y^{1/100}-2\mathcal S}
             \prod_{\mathrm{rows}}m_{r_0}^{7/5}m_s^{-9/10} .       \tag{3}
$$

One may retain each $2^{-k_s}$ in the monomial sum at success.
There is only a fixed number of unhit rows. The first sites of
Rows (2) cost at most $\exp(C y^{1/100})$ in total. One factor
$e^{-\mathcal S}$ pays all simultaneous descendant choices except
a fixed power of $1+y$ at insertion levels. Indeed for $j$ rows
one has $L_{i+1}^{4j}\le e^{S_i^{3/2}}$ eventually at each of
these late levels by Mesh. Level choices cost another fixed power
and $m_{r_0}\le L_{r_0}\exp(y^{1/100})$.

The chain sum with a length above $H$ gains $C e^{-cH}$ by Hits
§2, uniformly in the translations. The preceding argument needs
only the coordinate offsets, not a choice of each bond of the
tails. Thus it proves (1) on this part. For the remaining terms
it also proves (1) if any $m_s>\exp(y^{1/20})$, by (3), or
if the total degree $k$ exceeds $y^{1/20}$, by (2).
This includes every remaining last leaf in the first case.
If there are no unhit rows, (2) applies with empty product
and empty demands.

## 3. Differentiation with all odd gains retained

Suppose all remaining actions are successes, $k\le y^{1/20}$
and $m_s\le\exp(y^{1/20})$. Use their finest level $l$. If
there are no actions omit the list at $l$. On the fine bonds
hold the first output, choices and later draws fixed as in
Conditional. The inspections retained from Rows (3) are at
levels at most $l$ and thus are held fixed too.

Use a fixed ordered list $J$ of at most $k$ centered coordinates
at $l$, with no restriction on their positions. For the selected
branch in §4 take $b$ unit left derivatives at fine bonds and
$q$ prescribed events in the geometry of Line (2), with
$b+q\le C_* y^{1/5}$. They translate with that root in an
allowed first-step residue. The required separations from the
fixed coordinate offsets within its group hold by §4. Denote
the derivatives by $\partial_u$ and the joint event by
$\mathcal B(u)$. With $T_{J;I(u),t}$, $d\mu,\mathcal Z$ and
$S_N$ as in Orbit,

$$
 \begin{aligned}
 &\frac1{V_N^r\mathcal Z}
   \sum_{\substack{u\\\mathrm{translation\ tuples}}}
        \int {\bf1}_{\mathcal B(u)}
              \|\partial_u T_{J;I(u),t}\|\,d\mu\\
 &\qquad\le C M^{-3p/2}
        \exp\{C y^{1/10}+C(1+k)\log y\}
                     y^{-b/16}e^{-qS_N^{3/2}/2}.                  \tag{4}
 \end{aligned}
$$

For no derivatives use Orbit (2). For the others use the
differentiated undivided polynomial of Line §§2–3, with
Gauge §3 for $J$ and Odd (8) for fine parity. In the derivative
partition every nonempty part on the Majorana density contributes
two slots. Each fine contact or internal deletion by the local
equation removes two. A replacement by a row keeps its slot.
First set aside operations on the columns $B_l,B_t$.

In bounding the kernel sums one can discard all terms having
a relative displacement greater than $M^{1/3}$ in a differentiated
part or a local replacement. Use the exponential contour bounds
of Bonds, the window radii of Line and the crude estimate Gauge
(4) on the remaining coordinates, with no gain. In particular
one may first remove all the event indicators here. At most
$C(1+b)$ steps of propagation are used, so even a tail bounded
by $C^b(1+b)!\exp(-c M^{1/3}/(1+b))$ absorbs all fixed powers
of $M$ and the exponential costs in (4). On the complement all
generated fine offsets stay within $o(M)$ of their own root.
Distinct groups of fine coordinates cannot contract across a
fixed physical gap. This argument never truncates an unhit
row of $B_l$ or $B_t$.

With neither column involved, each group has unchanged parity.
Use Orbit (3) on the terms with a joined derivative part, a long
endpoint or a crossing between the local boxes, after fixing
their relative offsets and before summing the numerical kernel
bounds over these offsets. The bounds can use the lift sums
of Odd §3. The cost of these terms is at most

$$
 C M^{-3p/2}\exp\{-cH+C y^{1/10}
                 +C(1+b+q+k)\log(2+y+b+q+k)\}.
$$

Here one uses exactly the summable tail of Line (4). No position
or residue count is made for the paths at this step.

For operations on columns keep the ordered exterior multiplications
of Moving and the deletions of Gauge §3. A derivative of $B_l$
gives a fine coordinate within the first support of the bond.
A contact into an unhit row of $B_l$ consumes the row and a fine
slot. On $B_t$ the two operations have the analogous output
multiplications. A column in a local equation costs also at
most the row sum $C R$ of its truncated inverse,
$R=\lceil y^{1/32}\rceil$. By Columns (7)–(8), for $i=l,t$
the cost per used column, summed over its derivative positions
if differentiated, is bounded by

$$
   C H_i^{-5/2+1/10}
       \le C M^{-12/5}\exp((12/5)y^{1/20})
       \le C M^{-2}.                                               \tag{5}
$$

For a differentiated column one can equivalently bound each
entry by (5) and sum its possible fine sites inside the first
support, paying a fixed power of $y$. These offsets are relative
to its specified bond. For a contact use (5) pointwise at the
site of the contracted coordinate. Two separated derivatives
on the same entry vanish. If a differentiated column subsequently
loses its new coordinate to a fine contact, the column has
already been charged. Such a contact removes a pair within
one region and needs no second column price.

Consequently with $j\ge1$ such column factors at least
$\max(0,p-j)$ lists still have odd count. Each use creates
or consumes at most one fine slot and the other operations
preserve parity separately. This includes a deletion at a
remote original coordinate, if allowed. Expand the finitely
many contraction choices **at their fixed indices** before
taking the translation bound. All unhit $J$ rows stay whole.
For each remaining list use Orbit (3), with any empty lists
summed at their original divisor. The number of assignments,
inverse bounds and derivative sums of Gauge §3 give at most

$$
 C M^{-2j-3\max(0,p-j)/2}
    \exp\{C y^{1/10}+C(1+b+q+k)\log(2+y+b+q+k)\}.
$$

The exponent of $M$ is at most $-3p/2-j/2$. In particular
a single column hit has not cost the gains of the untouched
regions. Both error bounds fit within half of (4) since
$(1+b+q+k)\log(2+y+b+q+k)+qS_N^{3/2}=o(H)$.

On the remaining local terms apply Orbit (2) before summation
over relative offsets. Keep the events in both readings.
With $\varepsilon=10^{-9}$, $\theta=3-2\varepsilon$,
$b_N=\lceil(\log y)^2\rceil$ and $K$ the separation constant
of Line, the cost per bond after the common factors is

$$
 C y^{2\varepsilon}\left(
      (16 K b_N L_N/R)^\theta+R^3 S_N y^{-1/2}
                      +e^{-cR}+R^4 e^{-S_N^{3/2}}\right)
                         \le \tfrac12 y^{-1/16}.                  \tag{6}
$$

Indeed the free trace in the internal contraction is zero in
color and the two surviving separated endpoints use the maximal
length of Line (5). The local error and failed-box costs are the
other terms of Gauge (5). The original $p$ coordinates use length
zero and stay outside all selected boxes. The inequality uses
$\theta/32-2\varepsilon>1/16$ and
$1/2-3/32-2\varepsilon>1/16$. This proves (4).

## 4. One branch read once

Use the shorter chain restriction. Take the first occurrence
in the given order with a tree tail of length at least $h_c$.
By Projection §§1,5 a monotone branch of length at least
$h_c/2$ is used once. It is disjoint in bonds from the other
tails at that occurrence. All kernel windows and their tests
are within $C H$ of the hit root. Other groups are physically
separated and other smaller gauge window sites have distance
at least $M^{2/3}$. There is no factor from the outside graph
left on the selected bonds.

At fixed offsets there are at most polynomially many relative
patterns to consider. For each tree record its last common
vertex relative to its endpoint, the endpoint residues modulo
the least power of three greater than $4D_*$, and the direction
and length of a possible partial larger run. Indeed no full
nonzero digit of larger place fits into a tail shorter than
$2D_*$. This is the count of Hits §3. Fix also the first-step
residue modulo $L_N$ in each direction. The selections within
one such pattern are translates with the hit root. Restrictions
from the other projections can be retained as an arbitrary
subset of tuples in (4). No stochastic success decision is used
to choose this subset.

Exclude the fixed number of balls of radius $C H$ about the
local kernel and slot positions with sufficiently large $C$.
Their intersections are contained in a fixed number of
parameter intervals of length at most $C' H$, since a monotone
subpath of length $m$ has endpoint distance at least $m/4$ in
the maximum norm. Choose $\lceil y^{1/5}\rceil$ segments as
in Line §4. With $n_*=\lceil C_1\beta_{\rm bare}
\log\beta_{\rm bare}\rceil$ selected bonds at spacing $d_L$
per segment, required length is at most

$$
     C\lceil y^{1/5}\rceil(d_L n_*+300H+1)=o(h_c).
$$

The fit and the bounds on $C_1,d_L$ are those of Groups §3.
A complementary interval of length at least $c h_c$ remains,
so the choices can preserve all the required separations.

For the list at $l$ apply Conditional on these bonds with the
whole undivided fermionic polynomial inside the integral.
The allowed additional multiplier is bounded by one and fixed
when these bonds alone are varied. This includes tests of $A$,
the short kernel windows, the other path factors, the inspected
fields and later draws. It also includes any coefficients
depending only on the fields at $l$ or coarser. It need not
factor across the segments. Take a test for each translation
separately. On each segment use the successive adjoint means,
one derivative, or a witnessed failure in Line §4. For every
combined choice restore the chart probabilities as there.
Then use (4) once on the translated list of derivatives and
events. The summed price per segment is at most

$$
      y^{-1/8}+C'_i y^{-1/16}
                     +C'_i n_*e^{-S_N^{3/2}/2}\le y^{-1/32},
$$

where $i$ is the final step index and $C'_i$ includes the
geometric derivative sum. Only the state and its actual columns
were differentiated. We have proved, for the entry $P_u$ of
the selected transport and the above bounded linear tests
$\Lambda_u$ on the output,

$$
 \frac1{V_N^r\mathcal Z}
 \sum_{\substack{u\\\mathrm{translation\ tuples}}}
   \left|\int P_u\Lambda_u(T_{J;I(u),t})\,d\mu\right|
       \le C M^{-3p/2}\exp(-c y^{1/5}\log y).                     \tag{7}
$$

The estimate holds whether the selected branch is at a two-hit
or a three-hit occurrence. In particular it does not require
a residual slot on the same branch.

## 5. Reassembling the actions

At fixed success monomials expand their projected generators
and bring all surviving centered rows to $l$ by Substitution,
as in Averages §2. Put these actions after the original fine
list in chronological action on the ket, preserving their
shuffle signs. Canonical reordering among the actions uses
only columns between their levels. An adjoint on the left
gives the column from its own level to $t$. These matrices
are fixed under the first-bond variations. On the short
displacements of Cuts §3 no adjoint has a contraction with
a fine slot, by the physical separation. One can first
restrict all displacements to $y^{B'}$ there. The complementary
bound of Cuts §3, with its extra $e^{-y^2}$, permits every
lost power of $M$ and the whole descendant enumeration.
The kernels in the remaining finite expansion have polynomial
absolute sums per slot. There are at most $C_d m_l^4$ choices
of a common-level coordinate and the total number of ordering
choices is at most $\exp(C k\log(2+k))$. The loss in using
(7) is thus at most

$$
      \exp\{C(1+k)(\log(2+y)+y^{1/20})\}
                      \le\exp(C' y^{1/10}).
$$

This proves (7) with a decreased $c$ on the actual fixed
action monomials. It is a bound on the same averaged sum of
moduli of integrals as the one majorized in (2), before
charging the suprema of the regular coefficients. Take the
geometric mean of the two bounds on that sum. This preserves
$M^{-3p/2}$ and gives $e^{-\mathcal S}$, the square root of
the cover and slot costs, and $(m_{r_0}/m_s)^{7/10}$ per
action. Restore the coefficients using the same Action (2).
The remaining power per action is
$m_s^{1/2-7/10}=m_s^{-1/5}$. Thus the entire descendant and
first-site sum costs at most $\exp(C y^{1/100})$ in addition
to the common power and the square root of the decay in (7).
If the action list is empty use (7) directly.

The polynomial pattern count, the grouped chain sums, and the
bounded absolute budgets of the other gauge and scalar sites
preserve that decay. Restoring the root prices of Count (2)
cancels $M^{-3p/2}$. Together with §2 this proves (1).
The short tails and the unmarked values of their three-hit
singlets have not been estimated by (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
