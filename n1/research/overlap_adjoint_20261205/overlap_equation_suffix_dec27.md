# Two ordinary gluino endpoints beside a microscopic force

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3d8c32204ee840a776acbda52310da3ed6335503**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Force (1)–(7)](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Source (3)–(6)](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Short §§1–3](overlap_coincident_marks_short_dec26.md)
  **0b96b8700d3fddc70fd4a95ace221cf8b8d4e113**.
* [Cover (1)–(7)](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Passage (1)–(6)](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Probes (1)–(3)](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Retained (1)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Groups §§1–3](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Bonds §§2–5](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving §§2–3](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Conditional §§1–3](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Averaging §§1–2](overlap_division_passage_dec24.md)
  **3bd287a89c41638c7a064e2696c8ba85c6715346**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Marks §§2–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products (6)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Breaking §§1–3](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Support (1)–(7)](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Rough (1)–(5)](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Contact (5)–(10)](overlap_equation_contacts_dec27.md)
  **6cedeb16068724934f00b64d74d5d7a1912d32c1**.
* [Curvature (7)–(11)](overlap_equation_curvature_dec27.md)
  **0e836e7dd081b9be914b7d5d1250124e2c7264eb**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.


## 1. The same-cell term

Use the single row $U$ of Force §1 at the same
microscopic start, fixed period $d$, observation
level $t$ and output history $A$ down from $t$.
Use the original spacing $a=a_N$, $M=M_{0,N}=a_0/a$,
$y=x_N=x+(11/(3\pi^2))\log M$, with
$M_{i,s}=a_i/a_s$, $m_s=M_{0,s}$, $H_s=M_{s,N}$.
First take the two truncations there. In addition
use the following estimate on the **marginal** on
$A$, with all centered output slots at $t$,
$$
 \left\|A_*\left(T_{U;\varnothing,t}\,d\mu/\mathcal Z\right)
               \right\|_{\rm TV}\le C_\epsilon M^\epsilon
                                \qquad(\epsilon>0).                \tag{1}
$$
Here $d\mu$ is the gauge and history integration
and $\mathcal Z$ the original vacuum.

We recall why this holds for the rows in use.
For the first five parts, Contact (8)–(10) and
the gluino bound after (10) give (1) on a list
without any further polynomial. There are no
polynomial incident terms there, and the output
deletion in (6) is restored by (2) of Contact.
Use (5) of Contact and Rough (1) for the full
gluino equation. For the three force stencils
use Curvature (7)–(10) and Limits (1), taking
differences for the collar. The clover divergence
and the two current derivatives are covered by
the current bounds of Contact. For the stipulated
failed root parts use Rough §2 and Support as
invoked there. In detail, on each charge-minus
site row the first reading, unread terms and
scalar forcing have the same bound from one
failed group as in the proof of Rough (3).
This uses the charge and symmetry of the whole
root test. The lifted gauge coefficient and
both current coefficients on this part are
bounded by $\exp(-2 S_N^{2-\epsilon})$ for
$0<\epsilon<1$, with
$S_N=\exp((\log\log y)^2)$. The remaining
charge-plus site row is the masked gluino
equation, covered by Support (4) as in Rough.
Use subtraction for the successful part.
The truncation error in (1) is bounded by
Force §2. The same proof permits the linear
combinations there.

Fix a cell of physical side $u>0$ of the nested
ternary grids and put $b=u/a$. Use Source §4
for the two ordered sites $z,z'$ in that cell,
the last common vertex $v$ of their paths, the
remaining lengths $l_z,l_{z'}$ and the signed
adjoint transports $Q_{v,z},Q_{v,z'}$ to $v$.
For fixed spins $\alpha,\beta$ form the measure
$D_{\alpha\beta}$ of Source (4) with the **single**
$U$ in place of the current pair. Explicitly with
$D_*=\lceil y^6\rceil$ it is
$$
 \frac{b^{-5}}{3\mathcal Z} A_*
 \left(
  \sum_{\substack{z,z'\ {\rm in\ the\ cell}\\
        \mathrm{ordered\ sites},\ \max(l_z,l_{z'})<D_*}}
  \sum_{\substack{i,j\\\mathrm{adjoint\ colors}}}
  (Q_{v,z}^{T}Q_{v,z'})_{ij}
     T_{U;\alpha i z,\beta j z',t}\,d\mu
 \right).
$$
The two color sums use the real adjoint metric
in the stated orthonormal frame. Upper and
lower array positions here follow the original
coordinate order. The measure retains the
centered output in its exterior coefficient
Hilbert norm. Bounded numerical multipliers
of modulus at most one on the ordered sites
are allowed. We prove
$$
        \boxed{\displaystyle \|D_{\alpha\beta}\|_{\rm TV}
             \le C_{t,d,u}\exp(-c\,y^{1/5}\log y).}                \tag{2}
$$
This is after projection onto $A$. Taking the
variation before that projection would give
only the loss $\exp(C_\delta y^\delta)$ from
Force (1) and the endpoint counts.

## 2. Short suffixes

Put $h_c=\lceil y^{4/3}\rceil$.
For $\max(l_z,l_{z'})<h_c$ insert the ordered
two-slot singlet as one even square-zero mark
as in Short §2. Use the connected sums rooted
at that mark with the variable cover exponent
of Cover (2) on the first
$m=\lceil\log_2(2y^{2/5})\rceil$ steps. The
hypotheses on the long walk in that proof are
unchanged. The sites cost $C a^{-4}(1+4h_c)^4$,
the two slots and paths have the same derivatives,
and the coefficient is $b^{-5}/3$. In particular
the bare total cost with the indicated reserves is
$$
             C a^{-4}b^{-5} y^C
                 \exp(C y^{-2/5}(1+h_c/b_N))
                       \le C_\epsilon M^{-1+\epsilon},             \tag{3}
$$
where $b_N=\lceil(\log y)^2\rceil$ and the last
bound uses $4/3-2/5=14/15<1$.

Here are the changes to include $U$. On this
initial stretch give its single mark radius
$M^{-1/2-\eta}$ for an arbitrarily small
$\eta>0$. By Force (4), with the factor $M$
restored, its per-anchor bound and hit in
the usual cover norms at level $r$ with
this radius are at most
$$
       C_\delta e^{C_\delta y^\delta}
           M^{-\eta} H_r^{1/2},\qquad N-m\le r\le N .
$$
On these levels $\log H_r\le m\log(\max_{N-m<l\le N} L_l)
=o(\log M)$ by Step with $L_l=a_{l-1}/a_l$.
Thus for fixed $0<\delta<1$ this hit is below
every fixed power of $y^{-1}$. Use the same
bound on a raw contact with a failed group as
in Force §3, allowing the polynomial powers
of $y$. If both marks meet that group only
one flag price is paid.

Consequently the bound $C_\delta y^{-1/2+\delta}$
on the **other** hits of Cover (3) remains
valid with this radius. In its tree sum (4)
the distinguished support is still the one
carrying the two-slot variable. There is at
most one further physical mark. Its terms
continue to use fixed cover reserves on the
ordinary side, including any chain in $U$.
On the joined side they have the ordinary
support projection of Cover (6), with the
same real Gaussian marginal, six derivatives
and second moments. In particular the spare
cover factor on the ordinary input pays its
size polynomial, and the small exponent on
the distinguished input is spent only on
the latter. Hence the $m$ steps with scalar
extraction cost $(1+C y^C)^{m+1}$ as in
Cover §§3–4. At $N-m$ the full exponent
two is available. Terms containing only
the extra variable, summed over all anchors,
cost $C_\epsilon M^{-1+\epsilon}$ by (3).
Those also containing $U$ cost
$C_\epsilon M^{-1/2+\epsilon}$ after undoing
the radius, taking $\eta$ and the earlier
losses smaller than $\epsilon$.

Below $N-m$ a remaining nonscalar term
with just the extra variable has total
root bound, at level $r$,
$$
            C_\epsilon M^{-1+\epsilon}H_r^{-3+\epsilon}.
                                                                    \tag{4}
$$
Indeed apply the even linear estimate without
child count of Short §3. The product of the
pre-ratio factors at the steps costs at most
$C_{\epsilon'} H_r^{\epsilon'}$ by the
choices of Breaking §1. The missing initial
ratios cost $(H_{N-m})^3$ which fits an
arbitrarily small spreading of the exponent
losses. Each new scalar is bounded at extraction
by the same argument, with only its incoming
levels needed. Their sum is at most
$C_\epsilon M^{-1+\epsilon}$.

On the step $r\to r-1$ where this term first
joins $U$, multiply (4) by the hit of $U$,
at most $C_\delta e^{C_\delta y^\delta}
M^{1/2}H_r^{1/2}$, by Force (4).
The resulting cost, including the fixed
powers of Step polynomials in Products (7),
is at most $C_\epsilon M^{-1/2+\epsilon}$
by using (4) with a smaller loss. The
remaining steps have the odd total-root
linear bound of Local §2 and no child sum.
There is at most one such joining, and
$1+N\le C(1+y)$ choices of its level.
In particular we have charged the **arrival**
of the two-slot variable before any growth
of the unscaled physical hit on lower levels.

In restoring at $t$ a pure scalar of the
extra variable can multiply the whole
unscaled physical marginal. Use (1) for
this term. There can also be two disjoint
nonscalar entries at the final level.
Use (4) with $H_t=M/m_t$ and Force (4)
even at cost $C_\delta M e^{C_\delta y^\delta}$
for that last physical entry. No physical
scalar occurs. With the fixed unmarked
cost of Limits (1), this proves the bound
$C_{\epsilon,t,d,u} M^{-1/2+\epsilon}$
on the short portion of (2).


## 3. Long suffixes without differentiation of a physical mask

Fix an ordered pair in
$h_c\le\max(l_z,l_{z'})<D_*$. In the integral
for **this pair only**, temporarily omit from
$U$ every root at periodic mesh distance at
most $\lceil y^3\rceil$ from either suffix,
including their vertices. These positions
depend on geometry only. There are at most
$C(1+y)^{18}$ omitted sites. By Force §2 and
Retained (1) with at most three prescribed
coordinates the absolute cost for this pair
is at most $C_\epsilon M^{1/2+\epsilon}$.
Summed with $b^{-5}$ over at most
$C a^{-4}(1+4D_*)^4$ pairs it costs
$C_\epsilon M^{-1/2+\epsilon}$, using smaller
losses first. The omitted sites will be restored
by this estimate. No physical subtraction at
the path has been made.

The remaining truncated row is independent
of the links in the two suffixes and the
entire first-step windows about the bonds
selected below, with their later draws held
fixed. In fact its raw dependence relative
to its root has radius at most $C(1+y^2+b_N)$
by Force §§1–2 and Breaking, Lemma 1.
Its slot is within the same radius.
Thus even for a hard mask no derivative
on that row will be needed.

Write $H=\lceil\sqrt y\rceil$ and
$R=\lceil y^{1/32}\rceil$. Use $k$ derivatives
and $q$ events on the longer suffix with
$k+q\le C_* y^{1/5}$ in the configuration of
Passage §§2–3, separated by $10H$ from one
another and from the prescribed slots $I$
at $z,z'$. We claim the bound with the omitted
roots understood
$$
 \frac1{\mathcal Z}\int{\bf1}_{\mathcal B}
      \|\partial_{\rm list}T_{U;I,t}\|\,d\mu
     \le C_\delta M e^{C_\delta y^\delta}
                   y^{-k/16}e^{-q S_N^{3/2}/2}.                   \tag{5}
$$
Here $\partial_{\rm list}$ takes one unit
left derivative in each selected link,
keeping all the conditioning arguments of
Passage fixed. Use $0<\delta<1/5$.

We detail the reduction to Force (1).
The only derivatives are on the output
columns and on the undivided state.
For the former use Moving §2 and Retained
(8), with physical slot cost $C_{t,d}a^{9/5}$
per differentiated column. For the latter,
each nonempty derivative part $J$ gives
$\lambda^T C(\partial_J D)\lambda/2$ in
field order on the original gluino $\lambda$
with charge matrix $C$. Keep the common
fine centerings, including contacts with
each inserted letter. The untouched row
is odd. With a fixed odd source on its
left it is even, so the grouping of
Passage §2 acts on one and the same summed
row whenever it is untouched. The paired
fine contractions differ in conversion
phase by $-1$ also in front of this row,
since two slots have been removed.

If a fine contact hits the row, its single
slot is fixed by the actual endpoint. The sum
of its coefficients at that fixed slot costs
at most $C_\delta M^{1/2}e^{C_\delta y^\delta}$
by Force §2, also for a displaced $D$-slot.
An equation contact with the truncated
inverse in Bonds (5) costs at most $C R$
additionally. Drop the event tests and
use Probes (3) with empty physical list on
the remaining prescribed coordinates.
By the partition and contraction count of
Passage (3), this costs at most
$$
       C_\delta M^{1/2}
         \exp(C_\delta y^\delta+
                  C(1+k+q)\log(2+k+q+y)).
$$
If the row is untouched but a derivative
part has at least two bonds, or an endpoint
is beyond $H$, the contour and inverse
tails of Passage §3 cost $C^k e^{-cH}$ per
ordered choice. Use Force (2), including
its omission rule, so the sum costs at most
$$
       C_\delta M\exp(-c H+C_\delta y^\delta+
                             C(1+k+q)\log(2+k+q+y)).
$$
Both estimates fit half the right side of
(5) at large cutoff, since $q S_N^{3/2}+
(1+k+q)\log(2+k+q+y)+y^\delta=o(\sqrt y)$.

For all remaining terms the actual local
equations in Passage §3 are unchanged.
At a successful bond read one endpoint with
$G_R D+ (1-G_R D)$ for the truncated free
inverse $G_R$ of Bonds (5). The internal
contraction retains the color trace zero on
the free term. The near remainder has bound
$C(R^3\tau(y)+e^{-cR})$ at the original
startup threshold $\tau(y)\le C y^{-1/2}S_N$.
The two surviving separated endpoints admit
the common length of Passage, with
$K b_N M_{N-l,N}\le R/16$ maximal in $l$,
where $K$ is the separation constant in
Force (1) through Probes (1). The gains
of Force (1) then cost at most
$(16 K b_N L_N/R)^\theta$, with
$\theta=3-2\varepsilon$ and $\varepsilon=10^{-9}$.
All other lengths are zero. In a failed
box use one flag among at most $C R^4$
positions. No surviving local operation
reaches the omitted physical neighborhood's
outer boundary. Keep the output minors as
wedges in box order. As in Passage (5) the
sum per derivative, after using Force (1)
once on the entire list, costs at most
$$
 C_{t,d} y^{2\varepsilon}
 \big[(16 K b_N L_N/R)^\theta+R^3\tau(y)
        +e^{-cR}+(1+R)a^{9/5}+R^4e^{-S_N^{3/2}}\big]
                                    \le \tfrac12 y^{-1/16}.
$$
Indeed $\theta/32-2\varepsilon>1/16$.
The original event factors keep $e^{-S_N^{3/2}}$
per event. This proves (5), including $k=0$
by Force (1). The auxiliary windows used in
this argument are fixed on the first conditional
draws. No variation of a discontinuous physical
factor through the gauge derivative is invoked.

## 4. Adjoint average and the ordered sum

The real signed product $Q_{v,z}^T Q_{v,z'}$
has an unshared monotone path of length at
least $h_c$, by Source §4. Choose
$b'=\lceil y^{1/5}\rceil$ segments as in
Passage §4 on that path. Its excluded endpoint
windows each have parameter length at most
$C H$ on the monotone lift. The required
length
$$
 b'\big(d_L\lceil C_1\beta_{\rm bare}
          \log\beta_{\rm bare}\rceil+\lceil300H\rceil\big)
                                  =o(y^{4/3})
$$
uses the bond spacing $d_L$ and constant
$C_1$ of Groups, with $\beta_{\rm bare}$
the inverse coupling of the Wilson term.
The conditional gauge law on the selected
bonds factors at fixed remaining links,
outputs and choices. The output state is
kept in the integrand. Apply Conditional
and Averaging as in Passage (6). At
$n_*=\lceil C_1\beta_{\rm bare}\log\beta_{\rm bare}\rceil$
bonds the conditional mean cost is at most
$y^{-1/8}$. The ordered geometric sum of
the derivative multipliers costs $C'_j$
at $j=J_N$, by the factor $1/\beta_{\rm bare}$
per differentiated mean. On failures keep
the full product and one of at most $C'_j n_*$
events. Applying (5) to the simultaneous
list gives per segment
$$
 y^{-1/8}+C'_j y^{-1/16}
                +C'_j n_*e^{-S_N^{3/2}/2}\le y^{-1/32}.
$$
These constants are fixed-ratio costs of Step.
The argument works on the full output
against any norm-one test of $A$. All that
is required of the two ordered transports
is one matrix entry, with the remaining
orthogonal factors in their original order.

Finally $b^{-5} a^{-4} M=a_0/u^5$. Including
all endpoint, color and spin costs in the sum,
the bound is
$$
          C_\delta(1+y)^{24}
                    \exp(C_\delta y^\delta-b'\log y/32).
$$
Use $\delta=1/10$. The short part and the
temporarily omitted roots cost
$C_\epsilon M^{-1/2+\epsilon}$, as proved
above. Remove the two truncations by Force
§2 on the fixed degree with polynomial site
costs. These estimates prove (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
