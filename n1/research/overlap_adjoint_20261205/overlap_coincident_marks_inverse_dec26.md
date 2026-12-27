# The inverse source map on several noisy grids and the limiting pair response

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the adjoint hypotheses and output of the following
estimates with November Proposition 118.6 and Lemma
118.7, pp. 954–955. All inversions below act on the
integrated source polynomial.

* [Joint (1)–(8)](overlap_coincident_marks_joint_dec26.md)
  **a3348140cdf037f67baf19cd973978ded77665be**.
* [Local (1)–(7)](overlap_coincident_marks_local_dec26.md)
  **63265d27875b070485be750f12df15deb2480396**.
* [Passage (1)](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Legendre (1)–(5)](overlap_coincident_marks_legendre_dec26.md)
  **7d81af69a0cf64755edfd1d10f6c5cbc408ddd6c**.
* [Exchange (1)–(8)](overlap_microscopic_marks_exchange_dec26.md)
  **99fcd470bc5b7c7757f1745d07e88af527def71b**.
* [Graph §§1, 4](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Block (1)–(4)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Amputation (1)–(12)](full_source_legendre_axial_dec07.md)
  **6bf054b919411cb4bde43e428df8ca2a752c26c7**.
* [Marked (1)–(10)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Two-current (9)–(19)](double_current_legendre_contacts_dec08.md)
  **b7e0a3ef6ad909ba5007fa9b676501a9a087f98a**.
* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Spin §5](overlap_spin_currents_dec25.md)
  **ff99dc9d737bb2273a0f3797c23706b79753916d**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Family (1)](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Joint limits §§1–3](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Line §§1–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Spin regulator §§1–2](overlap_spin_regulator_dec25.md)
  **e659b37f56ac5a4ba1bd13e4b9806ae4b4310ef4**.
* [Signed blocking §1](overlap_spin_blocking_dec25.md)
  **6fed84d8d5d02c84bd0cedd9387feaf24a0713ba**.

## 1. Coordinates and uniform inverse

Use the massless adjoint SU(2) Majorana overlap on the
selected fit with antiperiodic spin in all four directions,
periodic links and trivial center background. Use the
real gauge tilts of Graph §4, with no gauge invariance
restriction and with the common untilted denominator
$\mathcal Z$. Keep the entire undivided polynomial on
all ranks. At fixed period $d$ retain all coordinates
of the actual noisy $\chi_{b_i}$ of Blocking at
**distinct** widths $u_1<\cdots<u_p$ of Joint,
$b_i=u_i/a$, $a=a_N$, $p\ge1$. Use their original
dimensionless units as in Marked §1, so one divides
each noisy entry in Family (1) by $u_i^{5/2}$.
Use the left odd sources $\eta$ on these coordinates.
Keep any other ordinary noiseless rows, equations
and auxiliary rows of Joint as spectators. No
noiseless coordinate is inverted. Repeated uses
of a field refer to the very same coordinate.
Denote the other odd sources collectively by
$\omega$, excluding the two odd current sources
$\tau_1,\tau_2$ of Joint.

Use the convention of Marked (3), defining
$\varphi=\partial_\eta^L W$ from the logarithm
normalized at $\eta=0$ at the same spectator
sources and marks. In this section $W$ in a
derivative denotes that logarithm. In graph
integrals below $W$ denotes the measured links
as in Joint. Write $J$ for the linear matrix
of $\varphi$ at zero sources and marks other
than the real gauge parameters $g$. The row
index is the component of $\varphi$ and the
column is the differentiated source. Then
$$
 \boxed{\displaystyle
                       \|J^{-1}\|\le 4+2\sqrt3 .}                   \tag{1}
$$
This counting-space operator bound is uniform
also in the number of distinct grids, their spacing
ratios, volume and real tilt. For one grid the
stronger estimate of Amputation (9) applies.

At fixed links write $r_i=b_i/b_{i-1}\ge3$ for
$i\ge2$ and use the actual successive signed
coisometries $Q_{r_i}$ on the intervening links.
Let $S$ on the direct sum of the noisy coordinate
spaces have only the blocks
$$
          S_{i,i-1}=r_i^{-1/2}Q_{r_i}\quad(2\le i\le p),
              \qquad L=(1-S)^{-1}.
$$
They are real and spin blind. In the direct sum
metric $\|S\|\le1/\sqrt3$ because each input
contributes to only the next component. By
Blocking §3 and Signed blocking §1, subtracting
$S_{i,i-1}\chi_{b_{i-1}}$ from each successive
$\chi_{b_i}$ leaves precisely the fresh centered
noise on that interval. Its source form is
$c_{r_i}C^{-1}$ with $c_r=(1-1/r)/2$. The
first component has its own independent noise
of coefficient $c_{b_1}$ and mean
$b_1^{-1/2}Q_{b_1}\lambda$. This is a triangular
identity on all the retained coordinates before
gauge integration. In particular the same
random $L$ transports **both** ends of each
noise covariance. The charge matrix $C$ on a
direct sum denotes the diagonal list of its
original copies.

Let $G=JC$. On the invertible fine fields
define
$$
   G_1=c_{b_1}1+b_1^{-1} Q_{b_1}D^{-1}Q_{b_1}^T ,
       \qquad s_{b_1}=(1+b_1^{-1})/2 ,
$$
where $D$ is the original half-overlap. By
Amputation (5)–(7) the Hermitian part of $G_1$
is $s_{b_1}1$. Every nonempty kernel has at
least four slots by Spin regulator §2. Thus
both the unmarked vacuum and the two-source
coefficient vanish there, including the noise
terms. As in Amputation, the product with
the Pfaffian is the polynomial two-source
coefficient, continued by zero there. Higher
coefficients still use all saturated terms.
With $\mathbb E_g$ the positive tilted vacuum
on the original links and shared draws, the
quadratic coefficient of the logarithm gives
$$
 \begin{aligned}
      G&=\mathbb E_g
       \big[L\,\operatorname{diag}(G_1,c_{r_2}1,\ldots,c_{r_p}1)L^T\big],\\
   (G+G^\dagger)/2
       &=\mathbb E_g
       \big[L\,\operatorname{diag}(s_{b_1}1,c_{r_2}1,\ldots,c_{r_p}1)L^T\big]\\
       &\ge \frac{1}{3(1+1/\sqrt3)^2}\,1 .
 \end{aligned}                                                     \tag{2}
$$
Indeed $s_{b_1}\ge1/2$, $c_{r_i}\ge1/3$ and
$\|L^{-1}\|\le1+1/\sqrt3$. For any vector $v$,
$\|v\|\|Gv\|\ge\operatorname{Re}(v^\dagger Gv)$,
so the last bound proves (1) since $C$ is
unitary. No lower bound on the weight of the
invertible locus before vacuum normalization
enters this argument.

## 2. The comparison polynomial

From now on fix the dimensions, the fixed graph and
the observing level $s$. Write $y=x_N$ as in Joint.
All estimates are coefficientwise, include any fixed
numbers of derivatives in $g$ and are uniform on a
fixed parameter box, with constants depending on the
test bounds. Denote the spacetime and source choices
as in §1. In Joint (1) replace $\widehat Z$ by
$\widehat Z_\infty$ with the same mixed entries and
with the shared birth entries of their positive-width
limit. More precisely, in the triangular representation
above the noise matrix before the factor $C^{-1}$ is
$$
        L\,\operatorname{diag}(c_{b_1}1,c_{r_2}1,\ldots,c_{r_p}1)L^T .
$$
Replace $c_{b_1}$ by $1/2$ only. The other entries
already use fixed ratios. This gives the same rule
as replacing $a(\min(b_i,b_j)-1)/2$ by
$\min(u_i,u_j)/2$ in Contacts (1) with its site
pairing, then converting the noisy entries as in §1.
Keep the full ordered exponential. The new polynomial
differs from the old by $O(a)$ at every coefficient,
by $\|L\|\le(1-1/\sqrt3)^{-1}$ and fixed $u_1$.

Use the physical marginal with its auxiliary sources
and marks on each sublist, writing
$\nu_{s,N}(dA;\tau)$ for their sum with its
source monomials. Its empty mark coefficient is
$\nu^\varnothing_{s,N}$ of Local. The two-mark
coefficient is $\nu^{12}_{s,N}$ of Joint. Use the
centered auxiliary output and substitute the
requested auxiliary sources of $\omega$ in it,
including both species. In the following integrals
$H$ is product probability Haar on the microscopic
fundamental links and $h=h(W,A)$ is the joint
bounded Borel list of Graph. Define
$$
 \begin{aligned}
  P_N(g,\eta,\omega;\tau)
    &=\int e^{g\cdot h}\widehat Z_\infty(W)
              \,d(W_*H)(W)\,\nu_{s,N}(dA;\tau),\\
  R_N(g,\eta,\omega)
    &=\int e^{g\cdot h}\widehat Z_\infty(W)
          \mathcal L_N(W;\xi)
              \,d(W_*H)(W)\,\nu^\varnothing_{s,N}(dA).
 \end{aligned}                                                     \tag{3}
$$
Here $\mathcal L_N$ is the local polynomial of
Local (4), $\xi$ is the equation list among $\omega$,
and the elementary arguments of $\widehat Z_\infty$
are the appropriate components of $\eta,\omega$.
In particular $R_N$ has at least two equation sources.
The products use the fixed order with the same
permutations as in Joint.

For the actual microscopic integral $Z_N$ with the
two renormalized marks of Graph (4),
$$
 \boxed{\displaystyle
   Z_N/\mathcal Z=P_N+\tau_1\tau_2 R_N+
               O\big(\exp(-c y^{1/5}\log y)\big) .}                \tag{4}
$$
Indeed apply Joint (1), Local (5) and Block (1) on
proper sublists. The $O(a)$ change in the elementary
polynomial costs at most
$C_\delta a\exp(C_\delta y^\delta)$ including
the factor from Local (3), for every $\delta>0$.
Take $\delta<1/5$. Gauge derivatives only insert
fixed bounded factors at this step. The coefficients
of $P_N$ converge by Joint limits and Graph §4 on
the selected sequence, including with the test
bounds above. They are bounded also on the varying
graph if the comparison is made there. The coefficients
of $R_N$ have at most the growth of Local (3).

For a polynomial $Z$ in (4) use
$$
 \begin{aligned}
       W_Z&=\log Z(\eta)-\log Z(0),&
       \varphi&=\partial_\eta^L W_Z,\\
       \Gamma_Z&=W_Z-\eta^T\varphi,&
       \mathcal K_Z&=\Gamma_Z+\log Z(0),
 \end{aligned}                                                     \tag{5}
$$
at its inverse, suppressing the other arguments.
The vacuum division in (4) changes $\mathcal K$
only by a source-independent number. At zero
other odd variables the scalar at $\eta=0$ for
$P_N$ and for $Z_N/\mathcal Z$ has lower bound
$\exp(-T\sum_{i\ {\rm gauge\ labels}}\|h_i\|_\infty)$
for $|g_i|\le T$. The bound for $P_N$ uses the
actual unmarked auxiliary marginal on empty output,
a probability, and the independent measured Haar
image. Its quadratic inverse has (1) by the same
argument with $1/2$ in the first block of (2).
Thus all inverses in (5) exist with the spectator
variables and marks present. Indeed keep the
spectator and mark variables as unchanged coordinates.
The total linear part of the source change is then
block triangular with invertible diagonal. At every
higher degree solve by the same inverse linear
matrix on the error of that degree, as in Amputation
§3. All degrees are retained, including in the
inverse linear response at nonzero source.

## 3. Fixed classical field

Write $\eta_P(g,\varphi,\omega)$ for the inverse
of (5) for $P_N$ at zero marks. We have
$$
 \boxed{\begin{aligned}
   \mathcal K_{Z_N/\mathcal Z}
      &=\mathcal K_{P_N}
       +\tau_1\tau_2
            \left[\frac{R_N}{P_N|_{\tau=0}}\right]_{\eta=\eta_P}
       +O\big(\exp(-c' y^{1/5}\log y)\big) .
 \end{aligned}}                                                    \tag{6}
$$
For $\Gamma$ subtract also the change of $\log Z(0)$,
thus subtracting from the displayed correction the
same ratio at $\eta=0$. This last operation is at
**zero source**, which need not be the source of
the zero classical field when spectators are present.

To prove (6), first replace $Z_N/\mathcal Z$ by
the two displayed terms on the right of (4).
All the operations in (5) are finite compositions
of sums, products, positive scalar logarithms,
scalar reciprocals, the inverse linear block
and coefficient extractions. For example the
difference of inverse blocks is the first inverse
times the difference in reverse order of the
two blocks times the second inverse. The scalar
and inverse estimates in §§1–2 hold also with
the extra $\tau_1\tau_2$ term, which does not
affect those bodies. Higher differentiated
operations use the ordinary inverse and product
rules and a fixed finite number of factors.
The original error times any fixed power of
$C_\delta\exp(C_\delta y^\delta)$ is still of
the displayed size with $c'>0$ for $\delta<1/5$.
This proves the replacement including every
fixed gauge derivative.

In the logarithm the correction is exactly
$\tau_1\tau_2 R_N/(P_N|_{\tau=0})$. Its
square vanishes. The change of the inverse
source is also a multiple of $\tau_1\tau_2$
and so enters only once. At fixed $\varphi$
its contribution to $\log P_N$ equals its
left pairing with $\partial_\eta^L\log P_N
=\varphi$ at the old inverse. It cancels
the variation of $\eta^T\varphi$ in (5).
The correction itself only uses the zero-mark
inverse. This proves (6) with its plus sign.

In particular all coefficients containing at most
one equation source have the limiting transform
of (3) without $R_N$. The full equality to that
transform on **all** equation lists and profiles
is equivalent to Local (7). Sufficiency follows
from (6) and boundedness of the inverse on
the comparison polynomial. For necessity, one
can recover $\log Z$ from $\mathcal K$ by the
inverse of (5) with $\eta=\partial_\varphi^L
\mathcal K$ by Two-current (9). The body of
this last map is the inverse of $J$. Its inverse
is bounded on the fixed list because $J$ itself
is bounded by the convergent zero-mark source
calculation of (4). Equivalently undo the substitution
by $\eta_P$ in the correction of (6), multiply
by $P_N|_{\tau=0}$ and use the necessity tests of
Local §4. These operations show necessity for
$\mathcal K$ with its scalar included. No such
claim for $\Gamma$ alone is used.

## 4. No spectator variables and the role of several widths

Set $\omega=0$. Denote by $P_0,P_{12}$ the two
coefficients of $P_N$ on the empty and full mark
lists. The singletons vanish here by fermion parity
of the physical marginal with empty auxiliary output.
Thus for the two-current derivative $F$ of Legendre §1
at the prescribed classical coordinates of all grids,
$$
 \boxed{\displaystyle
    F(g,\varphi)=
       \left[\frac{P_{12}}{P_0}\right]_{\eta=\eta_P(g,\varphi,0)}
            +O\big(\exp(-c' y^{1/5}\log y)\big) .}                 \tag{7}
$$
Indeed (6) has no equation correction here, and
the inverse change for the mark coefficient of
$P_N$ cancels exactly as in the preceding argument.
This formula includes the exchange of the original
integral before passing to the comparison.

More precisely the original inverse-Hessian exchange
of Marked (4) is $O_\epsilon(a^{3-\epsilon})$
at **every** coefficient for $\epsilon>0$ on
this fixed list. For one current, resolve its
fine source part on the least noisy width using
Joint §3, restoring the fixed conversions from
Family (1). At any positive odd degree $k$ before
the noise factors, its integrated coefficient
costs $C_\epsilon a^{k/2+1-\epsilon}$ by Exchange
(4). Here the extra connectors, shared noise
coefficients and gauge derivatives can be used
as bounded multipliers on $W,A$. This use of
Exchange (4) follows directly from its two
estimates on each set of sites. An available
path is bounded in variation on the complement
including these multipliers, and on all remaining
configurations their suprema multiply its endpoint
estimate. The same argument works when the
linear combination of least-width rows depends
on the measured links, by resolving its finitely
many entries first. The zero degree and all even
degrees are zero for a single current. The
noise exponential uses only even degrees and
is bounded at fixed degree. Thus after restoring
it the cost at every coefficient is at most
$C_\epsilon a^{3/2-\epsilon}$. Division by the
unmarked polynomial, differentiation in $\eta$
and substitution of the actual zero-mark inverse
preserve that bound by (1), (4)–(5), since those
unmarked coefficients and scalar reciprocals
are bounded. The inverse of the full source
Jacobian has the same boundedness by terminating
expansion around $J$. Using both differentiated
currents with half the permitted loss proves
the exchange estimate. This proof does not
cancel the link-dependent noise from an
integrated ratio.

For one width $P_0$ and $P_{12}$ have the common
factor $\exp(\eta^T C^{-1}\eta/4)$. This yields
$\eta_P=2C\varphi$ and the comparison $\Gamma$
is $\varphi^TC\varphi$, with zero positive-degree
two-mark derivative. The sharper information
on the actual microscopic pair is, with brackets
denoting classical degree and $\mathsf T_N(12)$
the field-order expression Graph (4),
$$
 \begin{aligned}
 [F]_0&=-\langle\mathsf T_N(12)\rangle_{g,0}
                                   +O_\epsilon(a^{3-\epsilon}),\\
 \|[F]_2\|&\le C\exp(-c' y^{1/5}\log y),\\
 \|[F]_k\|&\le C_{\epsilon,k} a^{k/2-1-\epsilon}
                                             &&(k\ge4\text{ even}).
 \end{aligned}                                                     \tag{8}
$$
Use Legendre (2) and Passage (1) with the uniform
bounds on the tilt and on the inverse of its
ordinary scalar. The zero-degree error vanishes
for invariant gauge tests. Odd degrees vanish.
For equal current chiralities Legendre (3) gives
$a^{k/2-\epsilon}$ at all positive even degrees.
The exchange at one width retains the stronger
$a^{3+k/2-\epsilon}$ of Exchange (2).

For several widths with a factorized tilt
$e^{g\cdot h(W,A)}=Y_g(W)Z_g(A)$, the common
measured integral in (3) again cancels from
$P_{12}/P_0$. This applies, in particular, when
only the measured links or only the auxiliary
gauge arguments are tested. For a general joint
tilt, put $p_i=P_i(g,0)$ and $B_i=[P_i]_2$
in source degree for $i=0,12$. If $J_P$ is the
linear source matrix of $P_0$, the quadratic
comparison coefficient in (7) is exactly
$$
      \left[\frac{p_0 B_{12}-p_{12}B_0}{p_0^2}
                              \right]_{\eta=J_P^{-1}\varphi}.
                                                                    \tag{9}
$$
This follows by expansion of the ratio and using
only the linear inverse on its degree two part.
A shared connector between widths can depend on
$W$ inside both integrals. There is no general
cancellation of that multiplier by one-grid
coisometry. Formula (7) retains the entire
mixture, including all higher degrees of its
logarithm and inverse. No claim of a nonzero
physical gluino exchange or of matching the local
Ward variation is made here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
