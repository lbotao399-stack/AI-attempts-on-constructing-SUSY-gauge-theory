# From opposite fluxes to the derivative of the magnetic ratio

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Take the cutoff limit at a fixed physical
period $d=3^i$ with $D_i^A>0$ in
[Magnetic denominators](magnetic-denominators.md).
All measurements of fields are in the original fixed scheme
on A, including those used in P. In A let $J,\bar J$ be the
unit current selected in [Separated currents](separated-currents.md)
and its reflected partner in the conventions of
[Charges §2](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md).
Use both spin components. Put
$t^\nu=(\gamma_\nu C^{-1})_{\alpha\dot\alpha}$
as a two by two matrix. For $f=1$ near the support of
a local $g$ put
\[
  \omega_i\left(\bar J_{\rho\dot\alpha}(\partial_\rho f)
                                     J_{\mu\alpha}(g)\right)
            =m_i\,t^\mu_{\alpha\dot\alpha}\int g .
\]
Indeed the functional is independent of the shape of the
outer test by (1) of Separated currents. Translation invariance
on a small chart then gives a constant times the integral,
and the four-vector occurs with multiplicity one in the
product of the spinors under the proper signed permutations.
The field order in this equation fixes the sign.

We will obtain $a_i>0$ by the two nested fluxes in §3.
The result at this box, with $r_i=D_i^P/D_i^A$, is
\[
 \boxed{\displaystyle
       \partial_\delta r_i=-4\kappa_i d^4 e_i r_i,\qquad
       \kappa_i=\frac{\pi^2}3\beta_\infty',\qquad
       e_i=-m_i/a_i .}                                               \tag{1}
\]
Here $\beta_\infty'$ denotes the limit of the derivatives
on the selected suffixes in [Trace contrast (3)](trace-contrast.md).
The proof uses the rank of the **scalar** equation line in
that note. It avoids identifying a whole neutral null space
in the magnetic box. In particular no magnetic Ward identity
on a normalized magnetic Hilbert space is assumed.

## 1. Localizing one flux on a low field

Work first at this fixed $d$. Take separated tests inside
one lift. Center the response to a flux as a whole against
a separated word $W$. If the field under the flux has
weight $w=3$ or $7/2$, the centered response is represented
by a centered field through weight $w+1/2$ in the
original scheme. We detail the application of
[Action §2](../overlap_adjoint_20261205/overlap_supercharge_action_dec25.md)
and the error needed for the magnetic subtraction.

Let $\sum_x\chi_x=1$ on the lattice of spacing $a_q$,
with compact smooth scaled pieces and $f_x=1$ on a
larger neighborhood of each piece. Choose each pair by
translation and dilation of one pair. The joint term is
the sum of $J(\partial f_x)O(\chi_x g)$ over $x$, with
the reflected case defined identically. Separated
currents (1) replaces any outer test by these tests in
the cutoff limit for fixed $q$. In a signed lift use
the same transitions in the two factors. At finite
cutoff and $l\le q$ let $K_l$ be the sum of the
two-label connected arrays, with the supremum over
the variable profile $g$ taken inside. Take
$P_q=L^{-(7/2-w-1/50)q}$ and
$p_q=\exp(C(1+\log\log x_q)^3)$. Then
\[
  |K_q|\le p_q P_q,\qquad K_l=\mathcal T_l K_{l+1}+B_l,\quad
           |B_l|\le p_q P_q L^{-9(q-l)/5}.                          \tag{2}
\]
Here $\mathcal T_l$ is the unprojected linear return
including the child sum. Indeed at $q$ the two lift
sizes are bounded by $C L^{-(1/2-1/100)q}$ and
$C L^{-(4-w-1/100)q}$ by the lowest columns, and
the derivative costs $O(L^q)$. The scaled profile
width above $q$ is $b_q a_q L^{-9(l-q)/10}$ and
the prescribed width at $q$ on the coarser side is
at least $b_q a_q$ for large $q$. Thus multiplication
by $\chi_x$ costs at most a power of $b_q$ in the
norm used in [Fixed period §4](fixed-period.md).
The joint root estimate there and the count of
$C(1+n)^4 b_q^4$ near positions at cover $n$ give
the first statement. Below $q$ each separate array
costs $p_q L^{-29(q-l)/10}$ times its initial size
in the total root sum for one $x$. The number of
possible $x$ at a root is at most
$C(1+n)^4 b_l^4 L^{4(q-l)}$. The spare cover and
[Physical step (2)](physical-step.md) therefore give
(2) since $58/10-4=9/5$. The estimate includes
the corresponding products of the two open arrays.
No profile supremum has been taken outside the
sum over unknown supports.

Use the section $\mathcal D_l$ of the readings
through $w+1/2$, with affine profile readings in
the even case. Remove its projection at $q$,
leaving a remainder $Q_q$. At $l<q$ project
$\mathcal T_l Q_{l+1}+B_l$ onto $\mathcal D_l z_l$
and leave $Q_l$. The complement estimates of
Trace contrast §3 in the even case, and the
one-curl estimate with the slope paid by the
profile width in the odd case, cost at most
$C L^{-2/5}$ including the child sum. Thus
$|Q_l|+|z_l|\le p_q P_q L^{-3(q-l)/8}$.
Write $c_l$ for the full projected coordinates
of $K_l$. With the inverse lift $\mathcal L$ of
Action (11) put $v_q=c_0$. Then
\[
 \begin{split}
 c_l-\mathcal L_{l,0}v_q&=-\sum_{t<l}\mathcal L_{l,t}z_t,\\
 |K_l-\mathcal D_l\mathcal L_{l,0}v_q|
       &\le p_q P_q L^{-(q-l)/3},\qquad l\le q .                    \tag{3}
 \end{split}
\]
This uses $\|\mathcal L_{l,t}\|\le C_\epsilon L^{\epsilon(l-t)}$
and the geometric sum. Emission of a number from this
difference costs the same bound times a scale polynomial
and the forcing of (2). Keep the already emitted numbers
separately. Above $q$ the vector $v_q$ may be estimated
by a fixed power of $L^q$ from the finite inverse
products. All returns are at most polynomial in $L^l$
there.

At fixed $d$ take the expectation after joining a
separated spectator. A term joining $W$ for the first
time at $l$ uses the exponential
$e^{-c_{g,W} L^{19l/20}}$ from the read cover.
Below $q$ use (3) if the two labels have already
merged. If they are still separate use the two
single-array bounds in the proof of (2), summed
over $x$, with polynomial losses in $L^l$. This
also treats two independent terminal arrays before
the final expectation. Above $q$ use the exponential
with the polynomial bounds. As in Separated currents
§4 the sum over the remaining fixed number of joins
costs at most further powers in $L^l$. A standalone
emitted number cancels against the centered term.
Thus the error in the centered response is at most
$C_{g,W,d}p_q P_q L^{-q/3}$. In particular this tends
to zero for both weights. All estimates are made at
finite $q$ before passing to the cutoff limit, with
$N$ sufficiently large depending on $q$.

The projected vectors at each fixed $q$ are bounded
independently of depth. Take a diagonal subsequence
for their entries and the low field tests, with the
admissible compact profiles as in Fixed period §3.
In the finite-dimensional field spaces quotient by
the kernel of all centered separated tests. Finitely
many such tests separate this quotient by successive
intersection of kernels. The responses converge on
them by (3) and separated conservation, so $v_q$
converges in the quotient as $q$ increases. The
limit represents every centered test by the same
estimate, including tests of either parity. This
defines the two operators $\mathsf q,\bar{\mathsf q}$
on the stated low fields. For the odd outputs
there is no lower null ambiguity since the entire
$24$-direction reflected matrix has full rank by
Fixed period §4. On a separated null input the flux
response is zero, since the flux itself can be used
as a separated spectator in the defining test.

## 2. The charged vector and the shell signs

Write $T_{\mu;\alpha\dot\alpha}$ for the centered
class of $\bar{\mathsf q}_{\dot\alpha}J_{\mu\alpha}$.
It is conserved on separated tests. Indeed for
$J(\partial h)$ choose the outer cutoff equal to one
on all of $\operatorname{supp}h$ and with support away
from the spectators. Separated currents (1) on the
inner insertion gives zero. Also for any $h$ in a
chart the mean pairing of this outer current with
$J(\partial h)$ vanishes, by the definition of $m_i$.

For the two charged scalars $B_1,B_2$ use nested
cutoffs $f_2,f,f_1$ each one on a neighborhood of the
preceding support, starting with the support of the
profile of $B$. Test against a word outside the last.
The outer test for the current on the middle shell can
be taken to be $f_1-f_2$. Thus the flux of $T$ around
$B$ is the insertion
\[
   [\bar J(\partial f_1)-\bar J(\partial f_2)]\,
                                        J(\partial f)\,B .
\]
The second term gains another minus in moving the two
odd factors past one another. Apply §1 twice, starting
with the innermost factor each time. Charge two
excludes a mean on the result. Hence the flux is
$\{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}B$.

For clarity about the rank used to identify its
value, before equations of motion there are six copies
of the charged vector through weight four. For each
chirality these are the derivative of its mass, the
antisymmetric spin part of $X_\alpha\nabla_\mu X_\beta$
and one vector in the symmetric spin part. The latter
multiplicity is the signed rotation average of
$V^2(A-1)$ or $V^2(B-1)$ with the characters of
Separated currents §2, equal to one for each sign.
There are two independent equations per chirality.

* The first is the centered lattice product rule of
  [Action (21)](../overlap_adjoint_20261205/overlap_supercharge_action_dec25.md).
  The link difference telescopes on the closed lattice.
  Average placement over the two incident directions
  before reading. Its constant-profile weight-four
  projection is the antisymmetric vector.
* For the second take $X_\alpha(P_-DP_+X)_{\dot\beta}$
  and the exchanged version, as in Action (22).
  The near bracket with the same-site letter is a
  gauge term and vanishes **against the charged
  spectator** by the rank rule. It need not vanish
  on each gauge field as a matrix. The far bound
  is the one used for Separated currents (3). The
  initial symbol $\mathrm i\gamma_\mu p_\mu/2$ gives
  a nonzero symmetric projection, since only one
  spin index is contracted.

On this four-copy space the constant-profile
weight-four reading is bounded below, and the
arrays are bounded at startup. Use the subtraction
and return of Trace contrast (8)–(9) on this space.
In the affine profile block the inverse products
toward the fine end cost at most $C 2^{N-s}$
as in the proof of Action, Lemma 2. Indeed the
homogeneous factors on the two lower blocks are
at most $L^{-99/100}$ and $L^{-9/100}$ and the
upper block costs at most two for each step.
The off-diagonal sum is geometric. Thus the initial
reading changes after return by
$O(\sum_{n\ge1}(2CL^{-2/5})^n)$, preserving the
lower bound for large $L$. Normalizing the image
at zero costs at most $C_\epsilon L^{\epsilon N}$
by the segment bound of Trace contrast §3.
The residual then vanishes against all separated
tests by the joined cover. Take a limiting subspace
of the same dimension. It is null and carries all
four copies since traces of the fixed finite group
on the corresponding projections are continuous.
Finally the two derivative directions stay independent:
in units of the small scale $q$ the differentiated
separated mass matrix tends to an off-diagonal
nondegenerate form, by Fixed period §4 with a
derivative on the profiles. Take bumps near two
points whose displacement has nonzero tested
component. The cross kernel is proportional to
$|x-y|^{-6}$, the same-sign kernels vanish. A
hypothetical null direction, converted to unit
norm at each such $q$, contradicts that lower bound.
It follows that the charged vector response is
\[
   \{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}B
                =\sum_\nu t^\nu_{\alpha\dot\alpha}
                                   \partial_\nu(c B)                 \tag{4}
\]
for a single two by two matrix $c$ in the mass space.

## 3. A positive scalar coefficient

Take the small-scale basis of the two charged scalars,
with $c_q$ the corresponding matrix similar to $c$.
In this basis the change from the reference is a common
number times a matrix of bounded condition number. This
extra fact removes a possible nilpotent part in one step.
Indeed in the signed basis each charged reading matrix
is $L^{-3}(a_j1+b_j\sigma_1)$ by the two reflections
of Trace contrast §2, and $|a_j|\ge 3/4$ up to the
irrelevant common unit conventions. The sign-changing
part in [Same vacuum §3](same-vacuum.md) requires
occupation change or a forced flag. In the short
regular region with unchanged rank the oriented
contractions conserve integer charge, so this entry
is zero there. The remaining estimate of
[Tangent §2](../overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md)
costs at most $C x_j^{-2}$ after the polynomial step
losses at fixed ratio. Thus
$\sum_j |b_j/a_j|<\infty$ uniformly, and the product of
the condition numbers is at most
$\exp(C\sum_j |b_j/a_j|)$. This applies also to the
inverse matrices and survives the cutoff limit.

For the measurement of $c_q$ we use only separated products
of at most four original low fields. We specify how the
moving tests of [Short distance §§2, 4–6](../overlap_adjoint_20261205/overlap_short_distance_dec25.md)
apply in this box. For a fixed list on the $a_q$ scale
with separated scaled supports, the one-label and pair
bounds are those of Fixed period §4. For larger subsets
at $l\ge q$ the nonlinear forcing contains at least
two distinct profiles, hence the gain
$\exp(-c M_{q,l}^{19/20}/b_q)$ on top of the scale
polynomial, as in the two-label bound. Each proper
subset is bounded by induction, and the same
$M_{q,l}^{-7}$ suffices for the joint root after
the homogeneous recursion. At $l<q$ in the total
root sum each forcing has at least two factors
$L^{-29(q-l-1)/10}$ and the projection-free linear
multiplier is at most $L^{-29/10}/2$. Thus each
array and emitted increment costs
$p_q L^{-29(q-l)/10}$ by a geometric sum, increasing
the exponent constant in $p_q$ for the finite list.
The total emitted numbers are bounded by $p_q$.
Expanding by partitions after removing them, every
nonconstant terminal remainder costs at most
$C_{d,\delta}p_q L^{-29q/10}$ by the single A
division. The earlier step omission and change to
a retained start with $K=\lceil\sqrt{\log x_q}\rceil$
use the same induction with one changed factor,
costing at most $p_q(L^{-29K/10}+L^{-K/20})$ for
the scalar sums.

On the remaining $3K$ steps, a flat comparison error
in one constituent of the finite partition costs
$p_q x_q^{-1/2}$ before propagation, by the actual
principal calculation in Fixed period §4. Use the
coarse and fluctuation contractions on the same curl
slice, and on open spin ends keep the projected
subtraction before composing. The total linear
propagation costs at most $p_q^{C K}$ since each of
the at most four lines runs over at most $3K$ levels,
with at most three joins. Thus the error tends to
zero even after multiplication by a fixed power of
$p_q$. This gives the four-label comparison used below
in the original field order. In particular the
retained flat sums for these tests use the same
free kernels as the two-label tests. This invocation
of the separated limits uses no positive thermal
mass, magnetic comparison or coincident four-point
estimate.

Write $J=\Lambda_q O^{[q]}(\sigma_q S+\tau_q T^{\rm bare})$
in unit readings at $q$, $\Lambda_q>0$,
$|\sigma_q|^2+|\tau_q|^2=1$, where $T^{\rm bare}_\mu$
denotes the second current direction in Separated
currents §2. The reflected vector has conjugate
coefficients. Conservation and the separated
two-label limit imply $\tau_q\to0$. In fact the
divergence of $S$ is zero in the limiting test,
while that of the second direction has nonzero
two-particle amplitude by Short distance (22).
Smear its product with the reflected divergence
on two disjoint small balls to see a nonzero
response. This argument also proves uniqueness
of the conserved line. If the two directions
were conserved, invertibility of the current
change of basis would imply conservation of
the second direction at each $q$.

Take the four nested tests of §2 at that scale
with an additional opposite-side mass probe,
using two choices of each mass. The derivative
matrix in §2 is invertible after removing the
common scale factors. The two responses are
therefore related by
\[
   c_q/s_q = c_{\rm free}1+o(1),\qquad
   s_q=|\Lambda_q\sigma_q|^2
        a_q^{-1}(t_q\sqrt{\beta_q})^{-2}h^{-2}>0 .                  \tag{5}
\]
The two current derivatives of the cutoff functions
contribute $a_q^{-2}$ and the mass derivative on
the other side contributes $a_q^{-1}$. The two
extra insertions each have one curl and one spin
letter, giving the other factors displayed. The
common free coefficient in [Charges (4)](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md)
is $16\pi^4\kappa\kappa'>0$ with the physical
field order. Here $\kappa,\kappa'$ refer only to
the two positive separated kernel coefficients
in Charges (1). The sign uses the **outward decreasing**
cutoff in both fluxes. This is the supplied free
normalization, independent of the measured $a_i$.

By the bounded condition number already proved,
$\|c/s_q-c_{\rm free}1\|\to0$ as well. Taking traces
shows that $a_i=\operatorname{Tr}c/2$ is nonzero and
$a_i/s_q\to c_{\rm free}$. Thus $s_q\to a_i/c_{\rm free}$
and $a_i>0$, and $c=a_i 1$. In particular the
normalization $J/\sqrt{a_i}$ gives the translation
coefficient one on both masses. All scalar tests
of this identity are in the constructed A limit.

## 4. A scalar quotient sufficient for the magnetic comparison

Convert the spinor indices on $T_{\mu;\alpha\dot\alpha}$
by the inverse basis of $t^\nu$ and divide by $a_i$.
Take the signed-group average of the resulting tensor,
acting on field and vector indices simultaneously.
Call the centered average $\Theta_{\mu\nu}$.
The reflection used here is the **linear** symmetry
of Trace contrast §2. The action and mass sum are
invariant. Thus each conjugate has vanishing separated
divergence in its first index and the translation flux
on the mass sum by (4)–(5). The average does too.
All of this is in A. Choose representatives in the
low field space and average them as well. No symmetry
under exchange of the tensor indices is needed in
Trace contrast §5. This supplies the tensor hypothesis
there, giving its (13) and (15) on this trajectory.

We need that the **scalar** null space in $\mathcal S$
is one-dimensional. There is one direction by the
neutral equation of Trace contrast §4: extract a
limiting unit vector $v_Y/|v_Y|$ and apply the same
far-bracket estimate as in §2. Now suppose that
$\theta=\sum_\mu\Theta_{\mu\mu}$ were null. Its
minimal centered product with the two disjoint
masses, integrated at the trace position, would be
a constant times the mass pair. To verify that
assertion first localize at each of the two supports,
since away from them the connected insertion is zero.
Insert a radial cutoff of radius $a_l$ about the
individual position, with no differentiation of this
cutoff. The same two-label estimate as for the affine
test in Trace contrast §5 applies: the profile here
is bounded in the scaled norm and $\sigma=1$. Only
the weight-three mass sum remains in the limit, its
coefficient independent of the mass profiles. The
coefficient converges by a single nonzero separated
mass test. The claimed constant follows at every
fixed separation. But the row $R_{T,N}$ kills this
constant and its limiting value on $\theta$ approaches
$2\log(4/3)$ by Trace contrast (13). This contradiction
proves the assertion since $\dim\mathcal S=2$.
By Trace contrast (12) the limiting difference
$\mathfrak D$ on $\mathcal S$ kills exactly the
equation direction if it is nonzero, and always
descends to the scalar quotient. Its boundedness
on fixed representatives follows from (11) there.
The argument permits a further extraction in the
finite-dimensional dual.


## 5. The same scalar subtraction on the torus

Average the **magnetic measurements** over the
signed orbit of the transition pair, with the A
data and bare parameters unchanged. Denote the
averaged difference functional of Trace contrast §4
by $\mathfrak D^{\rm av}_N$. Conjugating integration
variables, relabeling spinor components and inverting
a transition on a reversed cycle identify the
partition functions on this orbit. A central sign
of a transition has no effect on the lifted
conjugation law. In particular the ratios
$r_{i,N}$ wherever defined and their derivatives are
unchanged. The averaged functional acts invariantly
on integrated low fields. No individual P ensemble
is assumed invariant under an axis interchange
moving its flux plane.

Use the partition of §1 on the whole torus with the
joint source
\[
     \mathcal J_{\mu;\alpha\dot\alpha,q}
       =\sum_x \bar J_{\rho\dot\alpha}(\partial_\rho f_x)
                                         J_{\mu\alpha}(\chi_x).
\]
At each fixed $q$ use the cutoff limit first.
In P each summand vanishes by Separated currents §4,
including every image of the seams. In A the sum
is $m_i t^\mu_{\alpha\dot\alpha} d^4$. Consequently
\[
   \lim_N\mathfrak D^{\rm av}_N(\mathcal J_{\mu;\alpha\dot\alpha,q})
               =-r_i m_i t^\mu_{\alpha\dot\alpha}d^4 .              \tag{6}
\]
Here it is essential to keep the sign of the odd
field order even when the summed insertion is even.

To compare (6) with the class of $T$, subtract
$O_N(v_q;1)$ of (3) using the A coefficients. Keep
the entire emitted number in A. It disappears from
$\mathfrak D_N^{\rm av}$, but a change in the
emission in P must be counted. Above $q$ every cost
is at most a fixed power of $L^s$ at level $s$, since
$q\le s$ and the number of profile pieces is at most
$C_d L^{4q}$. The magnetic comparison of Trace contrast
(11) there gives a sum bounded by
$C_d\sum_{s\ge q}V_s (x_s L^s)^C e^{-c T_s}$ with
$T_s=(n_s/b_s)^{3/4}$. This remains smaller than
every fixed power of $L^{-q}$ even with a fixed
power of $L^q$ for transmission down from $q$.

Below $q$ use the two types of input in (2)–(3).
For the merged one, apply the single-mark comparison
to $K_s-\mathcal D_s\mathcal L_{s,0}v_q$ as a whole.
For the unmerged terms the map of two polarizations
is bilinear. Difference its two inputs one at a
time, and its coefficients once at fixed inputs.
Each singleton from $x$ still has the separate
$L^{-29(q-s)/10}$ bound times its initial size.
For a change on one singleton at $l\ge s$ use instead
the product of the undifferenced estimate at $l$,
the winding cost at $l$ and the transfer $(CL^4)^{l-s}$.
Recover the original factor at $s$ with at most
$L^{29(l-s)/10}$ more. The sum in $l$ of these
losses times the winding factor is bounded by
$C(x_sL^s)^C e^{-c' T_s}$. Thus after the same count
of $x$ as in (2) one may take the product bound
from (2) with this extra factor. This is the two-mark
version of the complete-coefficient telescope.
It includes a scalar emitted at that very join
and remains valid when there is no further array.

With (3) the total scalar change and terminal errors
below $q$ are therefore at most
\[
 C_d p_q L^{q/50-q/3}
       \sum_{s\le q}V_s(x_sL^s)^C L^{s/3}e^{-c'T_s}
             +C_d p_q L^{q/50-q/3}=o(1).                          \tag{7}
\]
For the terminal product of two separate arrays
the $9/5$ gain in (2) is stronger. All volume prices
are at this fixed $d$, and no denominator in P has
been introduced. This proves the needed equality
after subtraction even when the individual numbers
being subtracted grow with $q$.

Convert (6) with the same inverse spinor basis, sum
the diagonal and average the A coefficient vectors
as in §4. The measured difference is unchanged by
this average since its magnetic measurements were
averaged over the orbit. After division by $a_i$
the scalar representatives converge **modulo the
scalar null line** to $\theta$ by §1 and equivariance.
An integrated derivative of a bilinear is zero.
The bounded difference on this quotient in §4 and
(7) give
\[
         \mathfrak D^{\rm av}(O(\theta;1))
                  =-4 r_i d^4 m_i/a_i .
\]
Trace contrast (15) holds for this average since
the bare Wilson insertion is invariant and the
ratio is the same on each term. Substitution proves
(1). It determines the finite-period number wherever
the ratio is positive. This is still a fixed-box
identity. Neither the sign of $e_i$ in a finite box
nor its vanishing as the periods grow has been used.
