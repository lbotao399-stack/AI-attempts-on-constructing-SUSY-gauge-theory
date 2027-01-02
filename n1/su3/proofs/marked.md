# Separate physical hits before closing the exterior vector

OpenAI Codex, 2027-01-01. E08, E10, E12. We apply
[the marked recursion §§1–3](../../research/overlap_adjoint_20261205/overlap_marked_action_dec29.md)
and [its output convention §§1–3](../../research/overlap_adjoint_20261205/overlap_variation_incidence_dec27.md).
Here [detector (3)](detector.md) allows a different
pair of inputs. We use [assignments](assignments.md)
on microscopic physical fields throughout.

## 1. The output left by a variation

For an ordered exponent $T$ on the ordinary physical
variables, write $\langle T;Y\rangle$ for the normalized
linear reading at any fixed $d,t$ of assignments §1.
This notation includes testing the exterior vector,
the history down from $t$ and the measured graph.
First use the actual unmasked coefficient and a
smooth test. With a primitive row of deletions let
\[
       I(R,T;Y)=\langle RT-\delta_R T;Y\rangle .                  \tag{1}
\]
Use this transpose also for an arbitrary bounded
output. The second term has no variation on $Y$.
If $Y$ is another polynomial pullback beside $T$,
the formula is its variation times $T$, **including**
the split second derivative between $T$ and $Y$.
This follows by expanding deletions (3) on $TY$,
with $\delta_R(1)=0$. For the measurement operation
$\mathcal M$ use incidences (3), giving the additional
negative commutator on the right. In particular $I$
vanishes exactly on the scalar unmeasured closure
$Y=1$. This statement includes a projected row if
its variation is projected with the contact.

For clarity one can always use charge components of
the **operators**. In a row of residue $z$ average
$U_\theta\delta_R U_\theta^{-1}$ against
$e^{-iz\theta}$ for the six angles of isolated §1.
Acting on a word of residue $b$ this keeps precisely
the output of residue $b+z$. The same projection on
multiplication gives the projected row. This proves
the scalar assertion and gives an unambiguous open
version without requiring an output to be invariant.
In particular a mixed gauge term across $P$ and
the exponent is projected *after* its two deletions.

One may do all source calculations below on this
unmasked reading and then expand the elementary
assignments with the rule of assignments §1 on
each term. The mask acts on the **original**
positions, including every position later absorbed
in a number. Use (1) on the corresponding term of
the linear reading with all the same multipliers.
This prescribes its weak action also on intersections
of masks. There is no commutation of a variation
with taking a conditional probability. For instance
for a differentiable family of conditional measures
the derivative on it is included by integrating
the product rule with the original weight first.
In general define this part by transposition,
subtracting all explicit differentiated factors.
All the terms on the right of (1) have a finite
variation at fixed cutoff. Use multiple §1 on the
collar, deletion chains and the finite history
pushforwards. Any derivatives on a graph of Borel
arguments are taken jointly and weakly. No estimate
here bounds the variation of an individual bare
output as $N$ grows.

## 2. Choosing the primary rows

Use the following products and **their own** exponent
incidences on each nonempty ordinary sublist,
in the original order of multiple §§2–3.
\[
 \begin{array}{c|c|c}
       &\text{singleton}&\text{variation}\\ \hline
  L&F=Z\mathcal E_1& Z\delta_{\mathcal E_1}\\
  G&-A=-Z\mathcal E_2& -Z\delta_{\mathcal E_2}\\
  D&-F+qA=J_N(\partial^c)-S&-\delta_L-q\delta_G .
 \end{array}                                                       \tag{2}
\]
Both independent input variations use **all** their
residues. Take $q=q_N$. In the first row keep the
small factor $r=y^{-1/6+\epsilon}$ with
$0<\epsilon<1/6$. Compute first for $L/r$ and $D$.
The row for $G$ is their exact combination by (2),
including the microscopic incidences. Equivalently
perform its own calculation with the same linear
splittings. One may also use any finite-plane row
$R^V$ with bounded $V$ of nulls (3), including the
gluino and gauge multipliers in any invariant
tensor channel. In that case use nulls (8),
subtracting the singleton mean. The $G^V$ terms
there enter with their indicated signs. They
contribute no variation on the output.

Both odd singletons have weight $9/2$. In units
of many (2) their raw costs *after* the indicated
division fit every loss $\eta>0$, by bareflux
and the logarithmic size of $1/r$. Their completed
products have uniform bounds at fixed period by
multiple (3) and detector (3). This includes
$L/r$ with the same factor on **every** incidence
involving the label. In the limit $D$ is the
positive derivative of $J$ in the prescribed
polynomial hierarchy. Only boundedness of $L/r$
is needed. The gluino and gauge rows are separated
at the original integration, before any limit.
In particular on uncentered ordered letters the
spin row $f=\xi^TC$ in $L$ gives
$-2Zu f\gamma(F)C^{-1}\partial_\lambda$.
In $G$ the coefficient is $Zu g_0^2/2$
on $f\gamma_\nu\lambda^a$ times the two
endpoint derivatives. Here $u=(h_Nt_N)^{-1}$.
These are ward §4 and supercurrent (1) in
their indicated orders. Each deletion in raw
order has sign $(-1)^{j-1}$ at the $j$th letter.
At identity an affine Cartan curvature in one
plane has nonzero first variation of the first
velocity. The second acts on a free link entry
with nonzero coefficient of the independent
octet letter even at zero curvature. The two
raw coefficients are independent. We also
give tests after integration below in the
elementary action.

## 3. Selecting the hits

Take independent nilpotent argument sources. Mark
a subset $H$ of the physical positions, with sources
$\zeta$ there and $\eta$ elsewhere. Put
$T_+=T_N(\eta+\zeta)$ and $T_-=T_N(\eta)$ including
the scalar correction of jetlimits. Use the primary
\[
        [(\delta T_+)T_+^{-1}-(\delta T_-)T_-^{-1}]T_+.           \tag{3}
\]
For instance for $T_+=T_- U$ this gives the
two-slot gauge contact in many (1) including
the cross term between $T_-$ and $U$, by skew
symmetry of $B$. These inverses are of polynomials
with unit constant term. Take the coefficient
on the full physical set. Let $A$ denote a
nonempty consumed set of physical positions
in addition to the distinguished one. Multiply
the exponent incidents there by
$\theta_A={\bf1}_{A\cap H\ne\varnothing}$.

Process the incident sets in increasing size as
in contacts §3, with the following exact additions.

* If the unmarked reduction of the pending
  block at $B\subsetneq A$ passes a term
  $K_{B,A}$ to $A$, add
  $(\theta_A-\theta_B)K_{B,A}$ at $A$. This
  uses all the terms from completing its
  single field, applying its equation to the
  remaining exponent and completing its error
  by many (5). Take the same signs, normal
  jets and translations throughout.
* For each secondary row $R_A$ in many (3)
  on the unmarked pending block at $A$, subtract
  $\theta_A I(R_A,T_N(I\setminus A);Y)$
  on its test, with its source sign. There is
  no primary output action in (3).

Indeed (3) selects precisely the primary blocks
meeting $H$ after factoring by $T_+$. If the
pending block on $B$ was multiplied by $\theta_B$,
its propagated terms carry that factor. Adding
the difference gives $\theta_A$ on the entire
pending block at $A$. Equation (1) gives exactly
the second subtraction when propagating a
secondary row. Both assertions follow by induction.
The second subtraction is necessary even when
the initial mark is only one argument. One can
recover every individual block. The alternating
sum over nonempty $H\subset K$ with coefficient
$(-1)^{|H|+1}$ selects $K\subseteq A$. Subtract
strict supersets to obtain equality. This also
specifies the signs for multiple identical fields
by polarization before identification.

## 4. Estimate on the completed action

Write $J_N(k(A))$ here for insertion of a block
of field and number coordinates **in the completed
product** on its complement, with the sign of
contacts (1). This notation for a contact includes
all relative jet indices. For example its field
has weight plus normal order at most
\[
            \Delta_0+\sum_{i\in A}(\Delta_i-4),
 \qquad\Delta_0=9/2\quad\text{in (2)} .
\]
Use the same unmeasured coefficients $k_N$ as in
contacts §3, now starting with the primary
variation and exponent incidents of §2.
If $\mathcal A_N(H)$ denotes (3) with all
the additions and subtractions above, then
\[
  \left\|\mathcal A_N(H)-
            \sum_A\theta_A J_N(k_N(A))\right\|_{\rm TV}
                              \le C_{t,d,\rho} M^{-1/25}.           \tag{4}
\]
Here (4) is on the unmeasured output with the
full exterior and history from $t$ and a fixed
higher smooth seminorm. With the measured graph
included use (6) below in the assignment norm
before the sum. All constants are for a fixed
list.

First, with just the active positions and
separated polynomial detectors, replace the
variation by its original product. The additional
hits of the detectors cost $C_d M^C e^{-cM}$ by
many §1. Each exponent contact reaching such
a detector is zero on the test, allowing for
the bounded central shifts. Thus the proof of
contacts (3)–(4) gives bounded $k_N$ for $L/r,D$
and for the other bounded null inputs, by induction.
All single and double hits entering the induction
have bound many (2). For an initial differentiated
current use its independent field profile, then
the difference, at a cost at most $C/a_N$,
already in the top. The averaged numerical jets
of multiple (6) have these same order bounds.
Use fixed linear decompositions, including on
the scalar meshes. The estimates with $K_N$
in many (4) are bounds on linear maps, so they
do not require scaling the actual decompositions
by a nonlinear factor. We get exactly
\[
     k_L+q k_G=-k_D,\qquad k_L=O_{d,\epsilon}(r),
                  \qquad k_D\longrightarrow k_J .                \tag{5}
\]
The last limit uses the two successive limits of
the detector matrix and the ordinary hierarchy.
At a fixed side the corresponding intermediate
limit is used. Bounded null inputs with iterated
limits likewise give contacts (2). Use the
uncentered basis first, moving each mean into
the number at the end. In (5) $k_J$ is the
full current contact on the positive derivative,
including its numerical coefficients.

For (4) retain the output when reducing the
whole pending block. The completed errors of
many (5) gain $M_{t,N}^{-1/20}$ in unmeasured
variation. For a secondary row only the part
in (1) that acts on the unused positions has
to be propagated. All other terms of that row
cancel with the stipulated subtraction. Thus
no derivative of a nonsmooth observation has to
be bounded as $N$ increases.

Here are details of extending the small error
bound to the measured output. Keep each merged
block with its original test addresses as in many.
Its bare terms have the fixed number of open slots,
finite stencils and exponentially summable chains
of multiple §1. At each transfer they have (4)
of many in place of (2) of multiple, with their
actual top. The joint forces differentiated
in forming a pending term still obey multiple
§1. A differentiated kernel with a previous
mark has polynomially many choices in the
chain length and the same two anchored sums.
Thus the bounds used in release §§1–2 for
the completed group hold with these labels,
including the power bound on their initial
total and the uniform bound after the first
clean step. In particular the latter follows
by the same jetlimits estimate with one
$\omega_l$ on a partition. On measured outputs
we obtain the following bound in place of
the right side of (4),
\[
 C_{t,d,\rho}\big(M^{-1/25}+e^{-c y^{1/40}}\big).                  \tag{6}
\]
Indeed the proof of assignments (2) just given
with the gain dropped bounds the error of the
comparison by the second summand of (6). In
its leading term the absolute envelope costs
only a polynomial in $y$ by assignments §3.
The gain $M_{t,N}^{-1/20}$ pays this envelope
with room for the first summand. In particular
use (4) on the unmeasured output and **(6) on
every measured output**. For scalar mesh
replacements use many §3 on the masked tests,
in all remaining derivatives. For a number
applied before measurement keep its original
arguments in the mask, or expand the number
after the mask on the surviving term. A fixed
power of $M$ bounds the absolute cost on the
other variables even before comparison, so
one may increase the mesh order by that power.
This proves the estimates on joint tests by
the tensor expansion of whole §3. They also
hold for each individual marked extraction by
the finite subtractions following (3).

With all marks the primary output contribution
is (1) plus the signed secondary outputs of §3.
Consequently in the scalar physical hierarchy,
or where all exterior hits are separated,
the contact formula recovers the full insertion
after centering. On an overlapping auxiliary
test one must add these outputs. The estimates
above make no zero assertion about that sum.
