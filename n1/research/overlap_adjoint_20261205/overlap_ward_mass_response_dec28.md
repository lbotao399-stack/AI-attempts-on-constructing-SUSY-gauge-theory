# The mass contact through all ages of the first Gaussian pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2, E12.2, E15.2, E16.2 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **44a194c3dfda82840e7c292453ee74150a4e52f6**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the centered field order and the left equation extraction of MassIntegral. This calculation uses unit covariance in MassGauge (1) at fixed blocking ratio. The comparison with the full history, including the inverse couplings, is separate.

* [MassIntegral](overlap_ward_mass_symbol_dec28.md)
  **9db9c35f2e7b8fbd1d67d51eaeb2e98cf2aa3c81**.
* [Super](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Bare](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Operators](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Rot](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Breaking](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [MassTree](overlap_window_tree_dec25.md)
  **002b3d6d8e26d18537b122bae1a9df1d572a4d68**.
* [MassLoop](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [MassPole](overlap_window_pole_dec25.md)
  **4aeccfbd196154aa6a6885ee2e334b5fca5e0674**.
* [MassGauge](overlap_window_gauge_dec25.md)
  **25bba83cdbfe256887b59afe61ea52c6561beb53**.
* [MassStep](overlap_window_step_dec25.md)
  **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
* [Identity](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Running](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.

## 1. The marked Taylor coefficients

Use the positive output of Super (9), charge
$-1$, and the contraction with $\varepsilon$
in MassIntegral §§1–3. In the two-slot factor
after the equation shift remove $a_Nd_N/2$.
Thus the shifted slot now contains the **unscaled**
clover $F$. Equivalently the insertion is $gJ_N$
in the terminology of the
[mass calibration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E07-2-gamma-trace-E2-mass-actual-complete-read-bridge-dec27.md),
blob **86b08e936bebc81763b7309df187f9d508f540e8**.
Use constant profiles in this calculation.
Thus $J_N$ still uses $F/g$ in its shifted
argument. The mark $gJ_N$ uses $F$. Neither is
the conserved current.
The mass comparator is the centered field
$\psi^T C P_-\psi/2$ at one site, where
$\psi=\lambda+\chi$ in Operators (3) and $P_-$
projects onto minus chirality. Both pairs acquire
the same minus sign in passing to the ket by
Operators (3). The comparator becomes
$-X^T C P_-X/2$, with $X$ the source letter of
Operators (1). Its only signed coordinate of
MassTree is the **unit minus** coordinate.

Work on the cover at fixed large ratio $L$.
Write $N$ here for the depth in this integration.
At level $j$ use $F_j^o$ of MassTree §1 with
the inserted pair above in place of the mass
at input root $o$, and $F_j^{M,o}$ for the same
construction with the comparator. They are the
Taylor tensors of the insertion through order
two in the link logarithms, after the two open
projections. In each case the input at the next
step is the sum over the $L^4$ children of the
specified root divided by $L$. In formulas with
no root restriction sum over all sites. The
one-mark variable $\mu$ of MassLoop has square
zero. It counts the insertion and leaves every
unmarked coefficient unchanged.

At level $N$ the color of the tangent in
$\mathcal X_\nu D$ is tied to the first minus
slot and its two endpoints are those of Bare (2).
The other minus slot and the shifted argument
are summed with the actual kernel. This gives
a gauge-invariant pair with two removals and no
closed contraction, also at nonzero link argument.
For the locality bound expand the differentiated
sign by Rot §2. A term with the specified tangent
must meet one of the two bonds at the root.
Anchor its differentiated factor there, sum the
two remaining strings outward with the two
geometric sums of Rot, and attach the clover to
the shifted endpoint. The multiplicity of
differentiated positions and of a fixed number
of further derivatives is polynomial in the
length. The same estimate holds with any fixed
number of moments in both slot distances and
the distance of the shifted argument from the
root, at a smaller positive exponential rate.
This also gives the finite lifted kernel with
the genuine spin signs, as in Breaking, Lemma 1.

The flat coefficient vanishes at $N$ since
$F(1)=0$. It stays zero by the flat transfer
of MassTree. Complete the next two orders in
based curvatures as in MassTree §3. Use its
exponentially weighted sums of absolute coefficients
in connected length, with the fixed lower rates
for generated terms. Denoting the degree in
based curvatures by the subscript after a comma,
$$
 \begin{aligned}
 F_j^o(0)&=0,\\
 \|F_{j,1}^o\|&\le C L^{-2}\sup_u\|F_{j+1,1}^u\|,\\
 \|F_{j,2}^o\|&\le C L^{-4}\sup_u\|F_{j+1,2}^u\|
                  +C_L\sup_u\|F_{j+1,1}^u\|.
 \end{aligned}                                                     \tag{1}
$$
Here $u$ ranges over children. Indeed the first
nonzero order annihilates a gradient in each
argument and already has the flat band ranges.
Its inherited part uses $L^{-1}L^4$ times two
flat ends of size $CL^{-3/2}$ and one row of
size $CL^{-2}$ for each curl. The second-order
terms from varying the ends, the stationary lift
and the completion of the first order use one
first-order coefficient. MassTree (3) bounds
all these products. The signed mass comparator
has bounded tensors by the same proof applied
to one signed component. It has constant reading
one in that component by MassTree §2.

## 2. Fluctuations with two and four slots

Use the flat Wick transfer $\mathcal T$ of
MassLoop (1) at zero additional wave. Use
$Q_j^o$ of MassLoop (2) with the indicated
mark and **unit** conditional covariance.
Writing $W_1,W_2$ as there for the first two
Taylor orders in the conditional fluctuation
$Z$, its expression is
$$
  Q_j^o=\left[\mathbb E\left\{
       \partial_\mu W_2(Z,0;0)+
              W_1(Z,0;0)\,\partial_\mu W_1(Z,0;0)
                            \right\}\right]_{>0}.
$$
The derivative extracts the marked coefficient,
and the bracket retains positive exterior degree.
In the second term the marked pair multiplies
one unmarked particle–hole pair. Thus besides
the two-slot term there is a four-slot term.
All have integer charge $-2$ at this order.
The first link derivative of the scalar and the
mean derivative of the gauge cubic vanish by
global color invariance, as in MassLoop §2.
A first unmarked correction coupled to the
flat marked input gives zero in both products
of MassLoop (1), since $F_{j+1}^u(0)=0$.
The same zero removes the wave derivative of
the flat mark.

Take $V_N^o=0$. At each step choose $\alpha_j$
by the whole signed constant reading $P_3$ of
MassLoop (3), with the indicated weight $h^2$
on a unit pair, where $h$ is the fixed slot
weight. In unweighted entries the recursion is
$$
 \begin{aligned}
 V_j^o+\alpha_j F_j^{M,o}(0)
  &=\left[\mathcal T\left(L^{-1}
           \sum_{\substack{u\ \mathrm{at}\ o\\\mathrm{children}}}
                        V_{j+1}^u\right)\right]_{>0}+Q_j^o,
                 &P_3 V_j^o&=0.                                  \tag{2}
 \end{aligned}
$$
The only possible constant reading has two
minus slots paired by the color metric. Their
alternating two-component spin coefficient has
one entry. No reality projection is necessary.
The subtraction uses the **mass** tree. It has
unit reading, while $F_j^o(0)$ is identically zero.

For some $0<\theta<1$ at fixed $L$ one has
$$
 \begin{aligned}
 \|F_j^o\|+\|V_j^o\|&\le C_L\theta^{N-j},\\
 \|Q_j^o\|+|\alpha_j|&\le C_L\theta^{N-j-1}\qquad(j<N).
 \end{aligned}                                                     \tag{3}
$$
Use (1) first. The two contractions in $Q_j^o$
cost at most $C_L$ times the incoming tree norm
by the rooted sum in MassLoop §2. Use the norms
of MassLoop §4, with two moments on the slots.
The four-to-four factor is $CL^{-3}$, from the
four open ends. Four to two costs $C_L$, including
the closed contraction. Two to two on the
zero-reading subspace costs $C/L$ and has zero
reading by MassTree §2. Thus $\alpha_j$ is
bounded by $C_L$ times the four-slot input norm
plus the norm of $Q_j^o$. The subtracted pair
has bounded norm. These inequalities are
triangular. Choose $\theta$ larger than the four
diagonal factors in (1) and here, all below one.
For a diagonal factor $r<\theta$, the sum at age
$n$ of $r^i\theta^{n-1-i}$ over $0\le i<n$ is
at most $\theta^n/(\theta-r)$. This proves (3)
with a fixed rate for each inherited operation.
In particular (2) retains every later contraction
of a four-slot coefficient into a constant pair.


## 3. The scalar response

Use the source-order quotient $K C^{-1}$,
the annihilator blocks $M,N$ and the free
inverse $\mathcal D$ of MassPole (1)–(3).
Here the $N$ in an annihilator block is a
matrix. The inverse is used only near zero
momentum. In those formulas take the tree
insertion $F_j^o$ with variable $\mu$. The
flat tree is independent of $\mu$, including
at nonzero momentum. For the response
$\delta K$ to one covariance or to a local
correction put $R=-\mathcal D\,\delta K\,
\mathcal D$. In this calculation the scalar
test is the minus mass part of MassPole (4),
$$
 \frac16\operatorname{Tr} P_-\partial_\mu R(0,0)
     =\lim_{t\downarrow0}\frac{t^2}{24}
       \operatorname{Tr}P_+\partial_\mu\delta K(t e_0,0).           \tag{4}
$$
Here $e_0$ is the time axis of MassPole,
$P_+=1-P_-$ and the trace includes color.
In fact $\mathcal D$ has no flat $\mu$
derivative, its slope is $\mathrm i\gamma_0/2$
and $\gamma_0 P_-\gamma_0=P_+$. For a perturbation
by $\mu F_j^{M,o}(0)$ summed over roots the
commutator of MassPole §1 changes $M$ by
$\mu N P_-$ at zero momentum. This gives
$\partial_\mu R(0,0)=P_-$ and test one.
Terms with at most one free pole and bounded
remaining factors after extraction of $\mu$
give zero. There is no kinetic term in (4).

Use $P_j^{\rm loc}$ for (4) on the local
correction $\mu V_j^o$ summed over roots, and
$J_j(d)$ for (4) on the quadratic Taylor
coefficient averaged with MassGauge (1) on
$|k_3|>d$. In this section $d$ is the auxiliary
momentum cut. Include both orders of $\mu$ in
the quadratic tree before extracting the response.
As in MassGauge §1 the scalar of the quotient
cancels, since its first link derivative has
zero color covector. We obtain
$$
 \begin{aligned}
 P_N^{\rm loc}&=0,\qquad
 |P_j^{\rm loc}|\le C_L\theta^{N-j},\\
 J_j(0)&=\lim_{d\downarrow0}J_j(d),\qquad
 |J_j(0)|\le C_L\theta^{N-j}.                                      \tag{5}
 \end{aligned}
$$

For the first line, the two external legs
must both join the perturbation by the quotient
subtraction. Multiplication by $\mathcal D$ on
both ends removes their free poles. One remaining
contraction on four slots has bound
$C_L(1+|k|^{-1})$ by MassPole §3. Its integral
is finite and the two moments in (3) give
continuity at zero external momentum. For the
second line, at $p=0$ the derivative of MassGauge
(2) inside the covariance contraction is
$$
 N_0^{-1}\left\{\partial_\mu M_2
    -(\partial_\mu M_1) M_0^{-1}M_1
    -M_1 M_0^{-1}(\partial_\mu M_1)\right\}.                        \tag{6}
$$
The outer blocks are at zero, the internal
inverse is at $k$ and the two first vertices
carry $k,-k$. There is no derivative of $M_0^{-1}$
or $N_0^{-1}$. Terms with $\mathcal D(0,0)$
vanish. For positive cut (6) follows by
ordinary differentiation of the finite separate
orders using the auxiliary period limit of
MassPole. The once-marked factors are bounded
by $C_L\theta^{N-j}$ from (1)–(3). There is
only one internal inverse, bounded by
$C_L(1+|k|^{-1})$ on the cube. With the gauge
covariance this gives an integrable majorant
$$
         C_L\theta^{N-j}(|k|^{-2}+|k|^{-3}).
$$
This proves (5) without a subtraction at small
$k$. The auxiliary period tends to infinity
at fixed cut before the soft test in (4).

## 4. Two evaluations and the sum

With $0<Ld\le1$ apply the two eliminations
of MassStep (2)–(4) to the same joint linear
law on the cut
$\operatorname{dist}(Lk_3,2\pi\mathbb Z)>Ld$.
In both evaluations give $\mu$ the factor $1/L$
on the input, give gauge amplitudes order one
and give $V$ order two. Use just degree two
and the coefficient of $\mu$.

* In MassStep (5) the flat squared smearing
  multiplier on the principal alias is
  $L^{-1}h_L(p/L)^8$ with $h_L(0)=1$.
  Together with the source factor this takes
  $t^2$ in (4) to $(t/L)^2$ in the input test.
  Other aliases have no soft double pole.
  A smearing or root rotation variation on
  one end leaves at most one free pole, since
  the shifted internal momentum is separated
  in the third cell coordinate. A quadratic
  external variation multiplying the flat marked
  pair gives zero. These are the two cases
  of MassStep §2, now with zero flat derivative.
  The additional slabs outside the native cut
  have width at most $C_Ld$ away from zero.
  Thus the limit of this evaluation is
  $P_{j+1}^{\rm loc}+J_{j+1}(0)$.
* Conditioning on the coarse links, the stationary
  block gives $J_j(Ld)$. The mixed fluctuation
  vanishes by independence and the mean of a
  quadratic coordinate change is zero by color.
  At coarse identity the full conditional block
  gives (2) before subtraction, hence
  $P_j^{\rm loc}+\alpha_j$. To check removal
  of its cut, apply (6) to the transferred
  quadratic ket **before** the conditional
  average as in MassStep §4. The conditional
  covariance is bounded on cell momentum by
  the slice gap. At most one internal inverse
  remains. The omitted part is bounded by
  $C_L\int_{|k_3|\le Ld}(1+|k|^{-1})\,d^4k
    \le C'_L Ld$. The same bound with displaced
  pole gives continuity after integration by
  first excluding a ball of radius $r$ around
  the pole, at cost $C_L r^3$ for $0<r<1$.
  The auxiliary thermal shell counts of
  MassPole §3 give the same integral limit.

Equating the limits gives
$$
 \alpha_j=P_{j+1}^{\rm loc}-P_j^{\rm loc}
                              +J_{j+1}(0)-J_j(0).                  \tag{7}
$$
No summation of a cut error over levels was used.

At the top, the unit Gaussian of MassGauge
uses the axes $\mathrm i\sigma_l$ with the
Pauli matrices $\sigma_l$. Bare §1 uses
$T_l=-\mathrm i\sigma_l/2$. In the former
unit coordinates the quadratic Wilson form is
one half the squared linear curl for unit
inverse coupling, because
$2-\operatorname{Tr}\exp(\mathrm i u\cdot\sigma)
=|u|^2+O(|u|^4)$. The completed inverse in
MassGauge (1) therefore has denominator
$X=4\sum_{\substack{l\\\mathrm{axes}}}\sin^2(k_l/2)$
in the midpoint basis. Each fluctuation
derivative in Bare coordinates gets $-2$
on changing to the unit axes. The fixed
tangent in $\mathcal X_\nu D$ stays in its
original coordinates. The two fluctuation
derivatives together give the factor four.

For the spin calculation use Operators (2)–(3)
with the independent centered auxiliary field.
After extracting the quadratic term of the
gauge amplitude, the external factors in (4)
keep only the two poles. A contraction of an
external leg with the auxiliary field costs a
constant and loses one pole. The internal
contraction from a centered mark to an action
letter uses $-D_0(-k)^{-1} C^{-1}$ in field
order. Thus the direct term and the two orders
of the exchange in (6) are exactly MassIntegral
(5). Equivalently expand the fixed-link
two-source quotient with the two-slot matrix
added to the positive exponent. Its direct
outer matrix is the marked matrix, and the
off-diagonal products carry the minus sign of
the inverse derivative. All closed components
are removed by division. On a constant external
pair with matrix $B_{--}$, (4) is
$\operatorname{Tr}(C_-^{-1} B_{--})/6$,
since the zero-momentum shift in the inverse
is $C_-^{-1}B_{--}$ by the same commutator
as for the comparator. The invariant color
trace gives three identical copies. This leaves
exactly the spin projection in MassIntegral §3.

It follows that $J_N(0)=4 I_{\rm mass}$.
Summing (7) and using (5), for every $0\le s<N$,
$$
 \boxed{\displaystyle
  \left|\sum_{\substack{s\le j<N\\\mathrm{levels}}}\alpha_j
                         -4 I_{\rm mass}\right|
                           \le C_L\theta^{N-s}.}                   \tag{8}
$$
Here the terms in the sum are those of (2),
including the regenerated two-slot terms. The
argument uses only the gapped Wilson sign and
free soft-pole tests on Taylor coefficients.
It does not assume a gap of the interacting
Dirac matrix.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
