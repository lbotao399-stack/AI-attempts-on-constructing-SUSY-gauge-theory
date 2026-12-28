# Absolute bounds for separated microscopic currents with growing lists of probes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **fcb94bfa2161585d3a5f3df348a6697047ad6014**.

Use the fitted massless SU(2) adjoint Majorana half-overlap,
periodic gauge links, spin antiperiodic on all four axes,
fixed smooth collar and orientation, zero angle and trivial
imposed center. Keep the positive exponent, every saturation
term and the original single vacuum division. Use the
almost-every-coupling and zero-energy selections and the
[November construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, 118–120, Proposition 118.6 and Lemma 118.7,
pp. 954–955) under the hypotheses of the following inputs.
The cutoff limit at fixed selected period precedes the local
period limit.

* [Paired](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Probes](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Amplitudes](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Matrix](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Columns](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Marks](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Squares](overlap_coincident_marks_squares_dec26.md)
  **31f226116b807d4c9c47e16294f860d50a0b0911**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Gauge](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Groups](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Passage](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Bonds](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.

* [Line](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Reading](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Conditional](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.

## 1. Measured histories with several whole rows

Use $d$ for the selected period and $t$ for a fixed observing
level. Write $a=a_N$, $m_s=a_0/a_s$, $M=m_N$,
$H_s=M/m_s=M_{s,N}$ and $y=x_N=x+(11/(3\pi^2))\log M$.
Use $S_N=\exp((\log\log y)^2)$, $b_N=\lceil(\log y)^2\rceil$
and the single increasing schedule of Step. Let $U$ be a
fixed finite ordered list of the microscopic clover currents
of Matrix (1)–(2), with their physical factors where applicable,
on bounded sets of smooth profiles of Products §1. Derivatives
on smooth profiles are allowed with the corresponding bounds.
Different positions of $U$ have supports at periodic physical
distance at least $\ell>0$ from one another. Take the literal
centered product, with no product subtraction at these positions.
Also allow $U$ empty. Write $T_{U;I,t}$ for the resulting
exterior coefficient vector on the entire auxiliary column
$B_t$, with the further ordered list $I$ of $n$ centered fine
coordinates. Keep the physical order signs, including on lifts.

Use the $q$ events $\mathcal B$ and the groups of Probes §1,
with separation $H=\lceil\sqrt y\rceil$, at most $C_* y^{1/5}$
groups of size at most $C_*$ and the optional bounded additional
list there. At each coordinate $i$ use a length $l_i$ as in
Probes (1), in particular $M_{N-l_i,N}\le R=\lceil y^{1/32}\rceil$.
There is no separation test against any of the summed current
sites. Put $\varepsilon=10^{-9}$ and $\theta=3-2\varepsilon$.
On the original history measure $d\mu$ with vacuum $\mathcal Z$,
for every $\delta>0$,
$$
 \boxed{\displaystyle
  \mathcal Z^{-1}\int {\bf1}_{\mathcal B}\|T_{U;I,t}\|\,d\mu
   \le C_\delta e^{C_\delta y^\delta-q S_N^{3/2}}
       \prod_{\substack{i\in I\\\mathrm{coordinates}}}
       C y^{\varepsilon/2} M_{N-l_i,N}^{-\theta/2}.}                 \tag{1}
$$
At arbitrary positions with $n\le C_*(1+y^{1/5})$ and no events,
$$
 \mathcal Z^{-1}\int\|T_{U;I,t}\|\,d\mu
   \le C_\delta \exp\{C_\delta y^\delta+
                               C(1+n)\log(2+n+y)\}.                \tag{2}
$$
These are Hilbert norms before gauge projection. Constants can
depend on $d,t,\ell,C_*$ and the fixed physical list bounds.
The cost per coordinate in (1) is uniform in the growing count.
In particular no factor $M^{1/2}$ per current occurs.

## 2. Connected current estimates in the two positive readings

Split each current into chiralities. Append the coordinate
pairs to the output with their radii as in Probes §2. Apply
Reading (1) to the physical rows with this enlarged output.
The two factors for a partition of $U$ are nonnegative at
each history. Each selected current gives two different tags,
for its row and the partner of Paired §2 with the same
chirality. In either reading a single support therefore carries
at most two physical labels. Its singleton has odd parity,
and its pair has charge two modulo four. The scalar of either
is zero at every extraction. This argument concerns the pure
physical coefficient on that one support. A coordinate or
event added to the coefficient is handled below without any
scalar prohibition.

At a level $s\ge t$, for a connected pure physical coefficient
on $k>0$ labels the per-anchor bound, including a scalar at its
step of extraction, is
$$
             C_\delta e^{C_\delta y^\delta}m_s^{-k/2}.              \tag{3}
$$
Use also the evaluated hit bound of Marks §3 with the same
right side. At $N$ this follows from Amplitudes (3), Matrix
(1) and its bounded multipliers. It applies to the partner
with the conjugated test. There are only singletons at this
input. On one support, work on the translated arrays of
Columns *before* evaluation, through the entire interval.
The proof of Force (4)–(5) applies directly. In its units the
two present inputs already have the size of the divided row
there. The only readings are constant at weights $7/2,3$.
For clarity, linear transport from $l$ to $s\le l$ costs
$C_\delta e^{C_\delta y^\delta}(m_l/m_s)^{4-w}$ at weight $w$.
The zero-reading part has geometric bound in these units,
while Amplitudes (2) bounds each regenerated column on its
whole remaining interval. For the pair born on the step
$l+1\to l$ the mesh factor is
$$
                  m_{l+1}^{-1}(m_l/m_s)\le m_s^{-1}.
$$
The $1+N\le C(1+y)$ choices and the fixed number of endpoint
polynomials fit (3). Apply the hit bound only after this
transport. Removing an arbitrary set of sites from a current
before the transport need not satisfy this proof.

For a coefficient on two or more distinct supports the
evaluated arrays suffice. With the child count included the
linear multiplier in units $m_s^{-k/2}$ is at most
$$
 C_j L^{4-w-k/2},\qquad
 L=L_{s+1},\quad j=J_{s+1},\quad
 w=\begin{cases}7/2&k\ \mathrm{odd},\\3&k\ \mathrm{even},\end{cases}
                                                                    \tag{4}
$$
by Local §2. For $k\ge3$ the exponent is at most $-1$.
For $k=2$ the two original position records in the connected
output force a cover of diameter at least $\ell$ in physical
units. Paired (5) bounds the cost of going down one unit of
output exponent by
$$
                  C e^{-c_\ell m_s^{19/20}} .                       \tag{5}
$$
This applies at each linear step, also at a scalar exit.
Use the spare output exponent on that step with ordinary
input as in Paired §3. Thus (4) with the gain when needed is
at most $1/2$ eventually by Step (3)–(4). On finitely many
early levels use fixed constants.

At a nonlinear vertex of Products (7) the child units multiply
to $m_{s+1}^{-k/2}\le m_s^{-k/2}$. The remaining cost is a
fixed product of step polynomials. There are at most $k-1$
nonlinear vertices, at most $2k-1$ maximal linear intervals
and at most $(1+N)^{k-1}$ choices of vertices' levels per
labeled tree. On each interval use the one-support bound above
or (4)–(5). This proves (3) for every fixed $k$, with no
exponential loss repeated along a linear interval. A further
spare output unit on the last step of a multiple-support
coefficient supplies (5) in addition to (3) for restoration.
In particular the possible scalars sum over at most
$(d/a_0)^4m_s^4$ roots and all steps at cost
$C_\delta e^{C_\delta y^\delta}$, since
$m_s^4e^{-c_\ell m_s^{19/20}}$ is bounded. The same last-step
argument includes a scalar born at a nonlinear joining.
There are no products of overlapping *different* current
supports in this reasoning.

## 3. Growing probes

As in Force §4, start with coordinate radii $y^{-\varepsilon}$
and event radii $y^{-\varepsilon}e^{2S_N^{3/2}}$. For (2) divide
the former by $1+n$ and omit the latter. At the initial radii
the sum of the pure probe nonscalar costs over anchors and
nonempty subsets at level $s$ is bounded by
$C(n+q)H_s^{-\lambda}$, $\lambda=3-\varepsilon$, by Force (6).
Their combined hit is at most $y^{-\varepsilon/2}$ by Probes
§4. A subset with no physical label is unchanged by setting
all physical variables to zero.

Let $W_s(k)$ be the sum over anchors of the absolute connected
costs with $k\ge1$ physical labels and at least one probe,
at the initial radii, as in Force (7). Count each new scalar
once at extraction and propagate just the nonscalar part.
Then
$$
             W_s(k)\le C_\delta e^{C_\delta y^\delta}M^{-1/2}.     \tag{6}
$$
Indeed, root the sum at a mixed part when present. For a
distinguished part already containing all $k$ labels, use
Local (4) without the child count for its linear step. With
further pure probe parts the multiplier is at most
$$
  p_s\sum_{\substack{l\ge1\\\mathrm{additional\ parts}}}
                (p_s y^{-\varepsilon/2})^l\le 1/4 .
$$
Here $p_s$ contains the fixed products of step polynomials
of Marks §3 and Probes §4. Its supremum is at most
$C_\eta y^\eta$ for every $\eta>0$. The distinguished
choice cancels a factor in the exponential divisor and the
anchor shares sum to one, also on the excluded side. Hence
on sufficiently late steps the combined multiplier of the
old mixed cost is at most $1/2$. In particular it has no
factor $n+q$.

If the distinguished part contains fewer physical labels,
apply induction in $k$ to its total cost. Other parts with
physical labels number at most $k-1$. Their hits use (3)
or the lower-order (6) with the hit reserve. For $l$ further
pure probe parts the placements of these boundedly many parts
cost at most $C_k(1+l)^k$ after distinguishing the root.
The series with this factor and ratio $p_s y^{-\varepsilon/2}$
is bounded. Its extra factors $p_s^{k+1}$ and the bounded
number of factors $C_\delta e^{C_\delta y^\delta}$ fit the
right side of (6).

If there is no mixed input, distinguish a pure probe part.
The physical hits together cost at most the bound (3) with
$s+1$ and total count $k$. With the same series, the forcing
is at most
$$
 C_\delta e^{C_\delta y^\delta}(1+n+q)
        H_{s+1}^{-\lambda}m_{s+1}^{-k/2}
 \le C'_\delta e^{C'_\delta y^\delta}M^{-1/2}.                      \tag{7}
$$
Both exponents $\lambda$ and $k/2$ are at least $1/2$.
This is sufficient even when $k>2\lambda$. On the first
step use the same distinguished probe when a physical
stencil lies on a tested component. There are a bounded
number of possible roots per incident site and at most
$k$ such attachments. Keep the event and its original
seed first. Remaining factors of the size of the set and
fixed powers of $y$ are paid by the residual per-seed
gain of Probes §4. Physical attachments keep their
$M^{-1/2}$ per label. Thus (7) applies also there.
The geometric iteration and the fixed initial segment of
levels give (6), starting with $k=1$.

Increase the coordinate radii to
$y^{-\varepsilon}M_{N-l_i,N}^\theta$ for (1).
On mixed costs only, this costs at most $R^{\theta n}$
once, on the actual monomial. Since
$$
 \log M=(3\pi^2/11)(y-x),\qquad
 (1+y^{1/5})\log(2+y)+y^\delta=o(y)\quad(0<\delta<1),
$$
the sum of (6) over the steps after this increase is at
most $M^{-1/3}$ eventually. For pure probes use the final
radii at extraction as in Probes §4. Their accumulated
scalar and terminal cost is at most $C(n+q)$.

In either positive reading of §2 each coefficient of the
appended complete lines is nonnegative pointwise, by
Reading (1) and the selection of Probes §2. Enlarge to
three colors independently on each selected line and
dominate the events by their original tests. Restore
the unmarked majorant at $t$. Only boundedly many factors
of the restored exponential can contain physical labels,
since their variables square to zero. Thus before selection
of the requested coordinates each integrated positive
reading is bounded by
$$
 C_\delta e^{C_\delta y^\delta+C(n+q)}
           (y^\varepsilon e^{-2S_N^{3/2}})^q .                     \tag{8}
$$
This bound includes the original vacuum division. Apply
Reading (2) to the complementary assignments with the common
event indicator, select the first slot of each appended
line and divide by the square roots of the radii. Absorb
the event constants in the remaining event gain. This proves
(1) and (2), the latter with the extra $(1+n)^{n/2}$ from
the decreased radii. For a fixed additional list of
coordinates one can instead put those coordinates directly
among the rows of Reading (1) before taking the complementary
assignments. Each selected pair is a length-zero probe with
a fixed loss $y^\varepsilon$ on removing its radius. In
particular each such positive reading at unit radii separately
has integral at most $C_\delta e^{C_\delta y^\delta}$.
No inverse of a vacuum coefficient occurs.

## 4. Differentiated coefficients

Take a bounded list $I$ at arbitrary sites, and $b$ unit
left derivatives and $q$ event witnesses in the configuration
of Line §2, with separation $10H$ from one another and from
$I$ and $b+q\le C_*y^{1/5}$. The profile supports remain
unrestricted relative to all these choices. Keep the first
auxiliary field and later data fixed when differentiating the
undivided vector. Then
$$
 \boxed{\displaystyle
  \mathcal Z^{-1}\int{\bf1}_{\mathcal B}
       \|\partial_{\rm list}T_{U;I,t}\|\,d\mu
   \le C_\delta e^{C_\delta y^\delta} y^{-b/16}
                                e^{-q S_N^{3/2}/2}.}                \tag{9}
$$

As in Line §2 place the centered letters, including the
output, in the common compensating field. Differentiating
the exponent at a nonempty part of the bond partition
inserts the two original uncentered letters of Bonds (3)
with the factor $1/2$. In converting them back to centered
letters include every contraction incident to a new letter.
There are no additional contractions internal to the old
centered word. On a hit of an old slot, remove that slot
by the ordered left derivative. On moving the new letters
past an untouched row the sign depends on the order alone,
independently of the site summed in that row. The sign for
passing both new letters through a whole odd row is plus.
This keeps the untouched rows as whole linear forms even
when only one new letter remains after a contraction.
The equation step of Line §3 uses the same ordered rule,
with $-C^{-1}$ for an ordinary hit and $-D C^{-1}$ for
two equations, $D$ the half-overlap and $C$ the charge
matrix. These operations on the undivided polynomial
hold on the singular strata as well.

A derivative of an actual clover fixes its site to a
bounded neighborhood of that bond. The remaining slot
is a prescribed ordinary coordinate. The separated bonds
cannot differentiate a single clover twice. A contact or
equation into a current fixes the site by the local
pairing and removes the slot. For the truncated inverse
$G_R$ of Bonds (5), first sum its absolute row at price
$C R$. For a long contour term use the absolute endpoint
sum of Line §3 after fixing the clover site to that
endpoint. Thus a term with a hit on a physical row
gains $M^{-1/2}$ times $C_\delta e^{C_\delta y^\delta}$
and fixed powers of $R$. Apply (2) to the untouched
rows and at most $|I|+2b+|U|$ individual coordinates.
An additional hit on an already localized slot costs
no new site sum. The derivative or contact into $B_t$
uses Moving §2 and Retained (7)–(8) at cost $C_{t,d}a^{9/5}$
apart from the local inverse. No pair of the separated
derivatives acts on the same column entry.

Discard event restrictions on these terms and on the
other terms with a nonsingleton differentiated part,
an endpoint past $H$ or an interbox equation. By the
exponential contour and row sums of Line §3, the latter
terms gain $e^{-cH}$. The number of partition, ordering
and contraction choices is bounded by a fixed power of
$(1+|I|+|U|+2b)!$ times a fixed exponential. Together
the errors cost at most
$$
 C_\delta (M^{-1/2}+a^{9/5}+e^{-cH})
 \exp\{C_\delta y^\delta+C(1+b+q)\log(2+y+b+q)\}.
$$
For $0<\delta<1/5$ this fits half of (9), since
$q S_N^{3/2}+(1+b+q)\log(2+y+b+q)=o(H)$.

On the rest preserve the internal contraction before
taking norms, exactly $\tfrac12\operatorname{Tr}
(K_{\rm near}G_R C^{-1})$ of Line §3. It is internal
to an even pair. Thus its sign and the vanishing free
color trace are unchanged with any number of old odd
rows. Return the new endpoints to the original frames
before (1). At the two separated surviving ends of a
good box use the maximal common length with
$K b_N M_{N-l_i,N}\le R/16$, $K$ of Probes (1). For
the other ends use length zero. The possible bad box
supplies one flag among $C R^4$ sites. The resulting
cost per selected bond is at most
$$
 C y^{2\varepsilon}
 \left((16K b_N L_N/R)^\theta+R^3 S_N y^{-1/2}
                +e^{-cR}+R^4 e^{-S_N^{3/2}}\right)
                   \le \tfrac12 y^{-1/16}
$$
by Step, since $\theta/32>1/16$ and $1/2-3/32>1/16$.
The prefactor in (1) occurs once on the simultaneous
list. The bounded $I$ contributes only a fixed power
of $y$. This proves (9), with $b=0$ covered by (1).

## 5. One unused stretch

Use a product $W$ and complementary data $D$ as in
Passage §1 and Gauge §3, now with a stretch used once
of length at least $h_c=\lceil y^{4/3}\rceil$. Exclude
the bounded windows for the sites in $I$. The selected
bonds must be absent from $D$, including any functions
recomputed from them. Keep their full dependence in
$d\rho=\mathcal Z^{-1}T_{U;I,t}\,d\mu$. With probability
Haar measure $dg$,
$$
 \boxed{\displaystyle
   \|(W,D)_*\rho-dg\otimes D_*\rho\|_{\rm TV}
                      \le C e^{-c y^{1/5}\log y}.}                  \tag{10}
$$
Indeed take $b'=\lceil y^{1/5}\rceil$ segments of Groups
§3 and eight lists of $b'$ individual reserves, with
gaps $1000H$. The length is bounded by
$C b'(H+C'_j y\log y)=o(y^{4/3})$ for the delayed
first-step constants $C'_j$. There is at most one
derivative or failed-event demand per segment. The
conditional averages of Groups §3 and Conditional §1
therefore use (9) at exactly the required simultaneous
orders. As in Gauge §3 their cost per segment is at most
$$
     y^{-1/8}+C'_j y^{-1/16}
       +C'_j y\log y\,e^{-S_N^{3/2}/2}\le y^{-1/32}.
$$
Using the successful cutoffs of Passage §3, the discarded
part of both marginals costs at most
$C_\delta e^{C_\delta y^\delta}(C'_j)^{b'}e^{-b'S_N^{3/2}/2}$.
Retain the product of these cutoffs intact for the segment
bound. For the second estimate integrate eight times by
parts as in Passage §4, using the actual conditional density,
and (9) on every subset acting on the ket. In representation
dimension $n\ge2$ the coefficient variation on $D$ is at most
$$
 C_\delta e^{C_\delta y^\delta}
      \min\{y^{-b'/32},(C'_j b'y/n)^8\}.
$$
For $n_0=\lceil y^{b'/256}\rceil$ sum with the $n^3$
cost of Gauge (6). After the prefactor the bound is
$C(n_0^4y^{-b'/32}+(C'_j b'y)^8 n_0^{-4})\le C y^{-b'/128}$.
Choose $\delta<1/5$ and apply uniqueness on rectangles
as there. This proves (10) on the signed image, including
observations of the full output through $D$. It gives no
claim of pointwise Haar replacement on the original history.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
