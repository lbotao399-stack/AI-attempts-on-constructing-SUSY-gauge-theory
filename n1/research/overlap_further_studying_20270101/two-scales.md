# Two physical scales after cancellation of the free pairs

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We apply the algebraic results in
[First](../overlap_adjoint_20261205/reduced_differential_20261228/First.md),
[Incoming](../overlap_adjoint_20261205/current_rays_20261228/Incoming.md),
[Scale](../overlap_adjoint_20261205/current_rays_20261228/Scale.md) and
[Physical](../overlap_quantum_supercharge_rigidity_20261229/physical.md).
The issue here is the hypotheses on the **physical matrices**.
We keep the original denominator and the order of limits of
[Filtered charge](filtered-charge.md). We start the comparison
on the current, then use the shell in
[Product §1](../overlap_adjoint_20261205/reduced_differential_20261228/Product.md)
in reverse to control the curvature square. This avoids an
independent estimate on the curl.

## 1. A lower bound before the shell comparison

Use the centered complex, (2)–(5) of Filtered charge, on a
fixed cut $\beta\le 3L/2$, $L\ge 8$. In this note $L$ in the
cut is an integer unrelated to any scale ratio. Write $q$
for the lowering component of the charge, $p_i$ for the
holomorphic translations, $n$ for the weight in its spin
factor and $c_{\rm ph}$ for the exponent chosen to decrease
by one under $q$. In dotted indices use the notation of
[Current descent §3](current-descent.md) with the sign of the
character reversed if necessary. Exchanging the spin factors
gives the convention of First §1. Denote the opposite charges
by $Q_i$, so $\{q,Q_i\}=a\,d_i$ for the other two translations
$d_i$. We use $M=a_j^{-1}$ and $T_j$ as in Filtered charge.
Write
\[
 \begin{array}{lll}
 S=c_1\cdot c_2,& J_i=c_i\cdot b,& B=b\cdot b,\\
 C=p_2J_1-p_1J_2,& Z_v=c_v\cdot c_{vv},&
 X_v=c_v\cdot[c_v,c_v].
 \end{array}
\]
Here $J_i$ is the jet, and $C=c_1\cdot b_2-c_2\cdot b_1$.
By (5) of Filtered charge and the multiplicities of First
(7) we have **exactly**
\[
 T_jS=T_jX_v=0,\qquad T_jJ_i=\alpha_j p_i S,\qquad
 T_jB=\gamma_j C,\qquad T_jZ_v=\zeta_j X_v .                         \tag{1}
\]
The inclusion $K_j i_j$ on the doublet $J_i$ must land in
the line of copies of the physical highest current
$\bar J_{i++}$ of Current descent (7). Indeed through weight
$7/2$ only a curvature times a gluino is possible. Opposite
spin $1/2$ and $n=1$ leave just the indicated two components.
The scalar converting the physical current to this doublet
in normalized coordinates has magnitude
$M^{-1/2+o(1)}$ by Filtered charge (3), in the sense that
\[
                K_j^{-1}\bar J_{i++}=\lambda_j' i_jJ_i,
                   \qquad |\lambda_j'|=M^{-1/2+o(1)} .
\]
Both bounds use that the current is fixed and nonzero,
with no lower field. Likewise
$\|K_j^{-1}p_i\varphi\|=M^{o(1)}$ since the gradient has
nonzero top at four. Using (4) of Filtered charge and
Current descent (7) on this actual current, and the bounded
inverse on the image of $i_j$, gives
\[
       |\alpha_j|=M^{o(1)},\qquad t_j:=\|T_j\|\ge c|\alpha_j| ,
                        \qquad t_j\longrightarrow0.               \tag{2}
\]
The first equality includes an eventual lower bound by
$M^{-\epsilon}$ for every $\epsilon>0$. It does not mean a
positive limiting coefficient.


## 2. The moving expansion with its leading vector

We give the details for the physical version of
[Expansion Theorem 2](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md).
The replacement with remainder is [Local flux (3)](flux-collapse.md).
We also need convergence of its **coefficients**, in a norm
before division by any small matrix. Take fixed smooth
mesh shapes separated by a positive distance, at a late
interior level $j$. Use centered $K_j$ coordinates on the
inputs. Use one smooth unit-integral output shape $\psi$
with moments of positive orders through a sufficiently
large fixed order zero. Such a shape in any chosen ball
is obtained from a unit bump by successively correcting
each moment with its corresponding derivative. For cut
$u$ of the output parity, in $K_j$ coordinates the
replacement coefficient is bounded and tends to the free
Wick expansion through $u$ at the center. Discard the
unit for the centered replacement. When $u$ is one below
the first positive weight, use no output and an error
$M^{-u-1+o(1)}$. Indeed take the first positive cut
and bound the entire output against the fixed exterior
by Filtered charge (3), including its profile volume.

Here is the coefficient comparison. First work on the
full lists before projecting along the kernel, in the
$B_j$ coordinates of [Thin frame §5](thin-frame.md).
Use the earlier interior step $j'$ with
$R=M_{j',j}$ just attaining $\exp(\lambda^{7/2})$,
$\lambda=1+\log\log x_j$, $P=\exp(\lambda^3)$.
Then $P^C=R^{o(1)}$ and $R^C(\exp(-\lambda^4)+
L_j^{-\lceil\lambda^5\rceil/20})=o(1)$ for each fixed
$C$, where $L_j$ denotes the plateau ratio. On the
merged single insertion $G$ of Local flux §2 one has
\[
   \mathcal R G_{j'}=
       S_* \operatorname{diag}(R^{-v})\,\tau+O(R^{-2u}),\qquad
              \|\tau-\tau^0\|\le P^C R^{-3}.                       \tag{3}
\]
Here $v$ is the homogeneous weight, $\tau^0$ the
integrated free Wick coefficients on open polynomial
fields, and $\mathcal R,S_*$ the polynomial reading
and the triangular polynomial transport of
[Generation Lemma 2](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md).
Pure numbers are omitted. We justify (3) also for the
corrected weights.

* At $j$ use the comparison of Thin frame §§2–3 from
  $t=j+2\lceil\lambda^5\rceil$ for each subset. Retain
  the full polynomial on the open ends before extracting
  any numbers. The error is bounded by
  $P^C(\exp(-2\lambda^4)+L_j^{-\lceil\lambda^5\rceil/20})$
  in total norm. The window bound (3) there applies
  before root summation for the open slots, with the
  same terminal tails and profile derivative normalization.
  Terms with an exceptional hit, including a new clump,
  are inside the error by Local flux §3, the rare gain
  being applied to the **actual** extra read. In the
  surviving flat terms changing transport to the common
  root costs $P^C t_j^{\rm link}$, where $t_j^{\rm link}$
  denotes the small link scale of Thin frame (3), not
  the norm in (2). Covariantizing all factors at that
  root respects multiplication.
* In the regular coefficient the partition sum is
  the moment of the flat conditional map. The numbers
  on nonsingleton blocks already extracted above the
  merge must be included. On a singleton the correction
  cancels the numbers still to be emitted below the
  merge. In the flat window those numbers vanish by
  Wick order. Earlier levels contribute at most
  $P^C L_j^{-29\lceil\lambda^5\rceil/10}$ by the
  one-child total norm. These errors and the preceding
  ones may be multiplied by any fixed power of $R$.
  Thus through $j'$ the leading polynomial is the flat
  conditional image of the product of the original
  Wick stencils. Propagation of an already incurred
  error below $j$ uses a single **linear** total norm.
  For the leading polynomial the flat comparison on
  $[j',j]$ is included in Thin frame (3). The degree
  budget is the sum of those of the inputs.
* First contract the product in full covariance at
  $t$. Only lines between distinct stencils occur.
  The resulting Wick terms are transported by the
  open linear means to Wick terms at $j'$ by the
  composition identity of
  [Short Lemma 3](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
  Thus no approximation to a difference of two singular
  line values is needed. On the disjoint shapes the
  full lines in mesh units differ from the continuum
  ones by $O(P^C L_j^{-2\lceil\lambda^5\rceil})$ in
  each fixed derivative norm by the separated line
  estimate there. The integrated open polynomial
  moments converge with the same allowed $P^C R^{-3}$
  error by the stencil Taylor estimate and smooth
  quadrature. Derivative slots are taken in mesh units.
* Undo the Wick ordering in the reading at $j'$.
  Its finitely many moments cost $P^C$ by the
  exponential cover. Polynomial transport of a homogeneous
  field of weight $v$ gives $R^{-v}$ times the same
  polynomial to top order. A drop to $v'<v$ in step
  $s+1$ costs, relative to $R^{-v'}$, at most a scale
  polynomial times $M_{j',s+1}^{-(v-v')}$. This is
  the principal-alias calculation of Generation §4
  on the linear means, including the shift of the root.
  Summing the geometric tails with finitely many drops
  gives the same unipotent $S_*$ with both norms
  bounded by $P^C$ for the merged and the single
  insertion. This proves (3).

Apply (3) also to the output with arbitrary coefficient
$d$ in the full list through $u$. Its $\tau^0$ is the
profile moment map $\mu_\psi d$. The map has identity
diagonal and only mixes in the prescribed moments, so
it is invertible. The difference after matching in
Local flux §3 has norm at $j'$ bounded by
$P^C(1+\|d\|) R^{-u-1+1/100}$. For this estimate
apply the zero-coordinate induction (4) there with
the **actual initial norm** $P^C(1+\|d\|)$ at $j$.
There is no subsequent joining. The larger
$\exp(C\lambda^7)$ bound for the already solved
coefficient would not give convergence here.
Reading the difference, applying $S_*^{-1}$ and
multiplying the rows by $R^v$ yields
\[
  \|\tau^0-\mu_\psi d\|
     \le P^C(1+\|d\|)
             (R^{-1+1/100}+R^{-3}+R^{-u}) .
\]
This first bounds $d$ and then gives its limit.
Projection on the chosen sections converges by Thin
frame §5. The two compact symmetry changes tend to
the identity. This proves the stated coefficient
comparison. It uses the polynomial calculation of
Expansion Lemma 3 with the actual step inputs as
in [Corrected expansion §1](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md).

## 3. Passing a charge through the measured matrices

Let $E,V$ be two moving inputs with assigned tops $b,c$.
We use two operations.

* For the product, take disjoint smooth mesh profiles
  with integral one and sufficiently many higher moments
  zero. Translate them by $z$ and integrate the centered
  pair against $M^4 f(z)\,dz$.
* For the shell take [Ring (6)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md),
  including its factor $M^4$ and with $f$ on the receiving
  field. Use radial bumps $\chi,\theta$ there, and a
  holomorphic polynomial $g$ homogeneous of degree $m$
  in the difference coordinates, dual to $p_i$ and
  killed by $d_i$. The density is
  $g((d_1\chi_z) Q_2 E-(d_2\chi_z)Q_1 E)$ on the outer
  shell. Divide by $M^{3/2-m}$ and multiply by the
  unit phase normalizing the opposite charge. Indeed
  the derivative costs $M$, the charge $M^{1/2}$ and
  the difference polynomial $M^{-m}$. Use the same
  factor on both varied products.

For the two respective operations set
\[
 \begin{array}{c|c|c|c}
   &w& n_{\rm out}&c_{\rm out}\\ \hline
 P& b+c& n_E+n_V&c_E+c_V\\
 H& b+c-5/2-m& n_E+n_V-(1+m)/2&c_E+c_V+1 .
 \end{array}                                                       \tag{4}
\]
Here $c_E,c_V$ denote characters. The spin and character
columns prescribe projections on the **local output**.
No covariance under continuous rotations of a product
of two separated fields is assumed. Before these
projections represent the two operations through $w$
by bilinear matrices in $K_j$ coordinates.

For the shell expand the difference polynomial into
separate shapes. Taylor expand $f$ about $z$ on the
receiving shape. Order $k$ costs $M^{-k}$ and uses
the replacement of §2 through $w-k$, stopping at the
empty cut below the lowest positive weight. The Taylor
remainder can have any fixed order needed for each
exterior test by the distribution bound of
[Volume currents](volume-currents.md), exactly as
in Local flux §4. With the factor $M^4$ restored the
error on any fixed exterior is at most
\[
                        O_{f,W}(M^{3-w+1/40}).                      \tag{5}
\]
Indeed $3/200<1/40$ and all fixed powers of
$\exp(\lambda^7)$ cost subpowers of $M$. The convolution
of $f$ with $\psi$ can be replaced by $f$ within (5)
by its zero moments through order $2w+4$ and Filtered
charge (3). Transfer the Taylor derivatives onto the
output field with their distributional signs. The
maps $M^{-1}K_j^{-1}\partial K_j$ tend to the free
derivatives and are bounded. This follows on the full
list by the mesh derivative rule of Thin frame §5,
followed by projection along the converging kernel
and the two changes tending to one. Thus §2 proves
boundedness and convergence to the free expansion
of the matrices so obtained. The product needs only
the order-zero step.

For each operation let $P^0,H^0$ denote these matrices,
$P^1,H^1$ the ones with the first top raised by $1/2$,
and $P^2,H^2$ those with the second raised. The raised
assignments lower the corresponding $n$ by $1/2$
and character by one. All are at the same level $j$.
Apply (5) to the variation of the unraised outputs
by moving $q$ onto fixed exterior tests via
[Common domain](common-domain.md). The normalization
in Filtered charge (2) gains $M^{-1/2}$. On the other
side of the Ward relation both raised variations are
bounded in normalized coordinates by that same formula,
and the corresponding (5) uses $w+1/2$. On the shell
the mixed bracket gives an additional term with
$d_2 E,d_1 E$ against $d_1\chi_z,-d_2\chi_z$. Integrate
by parts on the disjoint shell. The two derivatives
commute, the polynomial is killed, and $f$ is on the
other argument. Thus this term vanishes exactly.
The scalar subtraction cancels by the vacuum Ward
relation. Finite detecting tests now give a bound
$O(M^{3-w-1/2+1/40})$ on the physical error. Applying
$K_j^{-1}$ through $w+1/2$ costs $M^{w+1/2-4+o(1)}$.

Project as in (4). The projection on the varied output
intertwines exactly with the charge. Apply $i_j$ to
both inputs, $\pi_j$ to the output and reuse the
symbols for the reduced operations. By Filtered
charge (4), for homogeneous inputs of bounded norm
we have
\[
 \begin{split}
 T_jP^0(E,V)&=P^1(T_j E,V)+(-1)^{|E|}P^2(E,T_j V)
                                      +O(M^{-9/10}),\\
 T_jH^0(E,V)&=-H^1(T_j E,V)+(-1)^{|E|+1}H^2(E,T_j V)
                                      +O(M^{-9/10}).               \tag{6}
 \end{split}
\]
The minus sign on the first shell term comes from
anticommuting the charge past $Q_i$. The second uses
the parity of $Q_i E$. All three matrices in a row
have the upper assignment $N_E+N_V$ for the product
or $N_E+N_V-2-m$ for the shell. The estimates are
used with these assignments in range. The smallest
unvaried shell top needed is $5/2$ on $B,S$ for
$m=2$, covered by the empty cut in §2.

In the free limit these maps on surviving inputs
are the ordinary product and the odd operations in
Ring Lemma 4. For the product the jet representatives
have no mutual contractions. The imposed moments
remove the higher Taylor powers. For a lowered input
in a varied matrix keep the **original** assignment.
The free operation is closed on the free closed inputs
by the same unprojected chain rule before reduction,
and closed separately at each homogeneous top. On
such inputs it has definite integer free charge
$k$ and projected weight $n$. In free cohomology
only $w=2n-3k/2$ can contribute. Thus the larger
assignment gives precisely the projected operation
on the lower inputs, as required in First §3.
No comparison needs the convergence errors of
the matrices themselves to be small relative to
$\alpha_j$.

## 4. Two normalizations and the range of the result

Use (6) on $B,S$ with $g=z_1$. By (4) the unvaried
output has $N\le3$, $n=1$ and character $-1$. It
therefore lies exactly in the two components $J_i$,
say $\sum_i u_{i,j} J_i$. Its limiting second coefficient
$u$ is nonzero. The second component of the variation
$H^1(C,S)$ along $p_2 S$ tends to $v\ne0$. These are
the two free evaluations in Product §1, with the **same**
phase of the opposite charge. By (1) and (6),
\[
            \alpha_j u_{2,j}+\gamma_j(v+o(1))=O(M^{-9/10}).
\]
Divide by $\alpha_j$ using (2). Thus
$\gamma_j/\alpha_j\to-u/v\ne0$. In particular the
physical curvature line is taken to a nonzero field.
To see the actual curl identity, the physical highest
line through four of opposite spin zero and $n=2$ is
unique, so $K_j i_j B$ spans it. The physical field
$p_2\bar J_{1++}-p_1\bar J_{2++}$ is closed by (7)
of Current descent. Its projection after normalization
onto $C$ is nonzero by the mesh derivative limit.
For an equality of fields one must also exclude an
unseen free pair component. Here is the short
argument of [Curl §1](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md).
The unique opposite scalar $\chi$ of highest weight
$3/2$ through $7/2$ is represented freely by the dotted
gluino times the dotted curvature. With $q'$ the other
component, $q'\chi$ spans the curvature line by its
nonzero free limit. If $L_-$ is the spin lowering
operator normalized by $[L_-,q']=q$, then
$3q\chi-q'L_-\chi$ is a highest vector of weight one
and opposite spin zero. Its line through four is unique
by the two-form count in Local rotations §2. It is
spanned by $p_1 R_{2+}-p_2 R_{1+}$, nonzero in the
free limit. Applying $q'$ to the vector gives
$-3q q'\chi$, nonzero by the shell estimate. Applying
$q'$ to the generator of the line gives $u_R$ times
the signed curl by Current descent (6), with
$u_R\ne0$. Thus the physical curl itself is exact.

Next divide (6) by $t_j$. The limiting rules on any
accumulation point of $T_j/t_j$ are precisely First (5).
For translation use $\pi_j M^{-1}K_j^{-1}p_i K_j i_j$,
an exact chain map with the free limit $p_i$. For
a product or shell every variation on the right of
(6) contains $T_j$ **before** division. The remainder
tends to zero by (2). By the uniqueness result of
First §4, each limit of norm one is a nonzero multiple
of the supplied $\delta$. Evaluation on $Z_v$ fixes
the scalar. Consequently with $s_j=-\zeta_j$,
\[
 \begin{gathered}
       T_j/s_j\longrightarrow\delta,\qquad s_j\ne0
       \ \text{eventually},\qquad |s_j|\asymp t_j,\\
     s_j\to0,\qquad \alpha_j/s_j\to0,\qquad
     \gamma_j/\alpha_j\to\rho\ne0 .                                \tag{7}
 \end{gathered}
\]
Here $\delta J_i=0$. This uses the uniqueness argument
only, without the old physical lower-bound hypothesis.

Finally build the vectors of Incoming (I4) for each formal
list $F$ of the jets of $S,J_i,B$. On a translated generator
use the full product of the normalized derivatives between
$i_j$ and $\pi_j$. In a product use any fixed bracketing of
the reduced $P^0$ above. Apply the first row of (6) divided
by $\alpha_j$ at each stage. The two already varied inputs,
one at a time, are bounded by induction after division.
By (2) the new remainder tends to zero. This proves
\[
       V_j(F)\to EF,\qquad
       T_j V_j(F)/\alpha_j\to E D_\rho F,                           \tag{8}
\]
where $E$ evaluates a list and $D_\rho$ is Incoming (I1).
In particular (8) holds for the two products of Scale
§§2–3. Their adjacent-rank argument gives $\rho=2$.
The statement also applies after projecting to the
assigned top grade, since the limiting vectors in (8)
are homogeneous there. We have proved both (a) and (b)
of Physical §1 on every finite cut.

We record the consequences using the finite algebraic
input of Physical §§2–5.

1. On the individual grades through $N=16$, the physical
   diagonal on the separated quotient after cancellation
   is conjugate as in Physical Theorem 7 to $s_j d(h_j)$
   with a common $h_j\to0$ and changes tending to one.
   This is the supplied identification up to a linear
   change of representatives. Higher individual
   coefficients cannot be distinguished by this test.
2. At $n\le4$ and **arbitrary** dimension, Physical
   Theorem 9 applies. In addition to the unit the
   physical chiral line survives. The remaining possible
   arrows that affect this range are
   \[
       (10,5)\to(6,2),\qquad (14,5)\to(10,2),\qquad
                                      (16,7)\to(12,4).             \tag{9}
   \]
   Each has at most rank one. The input to that theorem
   at unbounded $N$ is the first limit in (7) on each
   cut, as opposed to an extrapolation of the ranks
   at sixteen. The finite changes can be chosen on an
   exhaustion since the set of involved generators
   and operations is finite on each cut.

The two scales in (7) are both subpower in $M$. Neither
is the $M^{-6+o(1)}$ scale of (9). The error in (6)
still exceeds that latter scale. The general comparison
of the grade-preserving matrices beyond the stated
rank range, and the actual values of the three
lowering maps, remain open in this argument.
