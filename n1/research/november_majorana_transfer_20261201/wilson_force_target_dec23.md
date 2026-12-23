# Physical gauge equations beside the signed six-clover hierarchy

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D02 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC.
Input main **1e6186f8174bcbc70f2af02bffb99143cf0aad09**.
Assessment main **4eef54d95c2534afee3efbff966a9bdc761a4da1**,
ledger **f0cdf8ab520c34c9612c20eecc07db6262ac2d47**.
Output [November Majorana transfer](./). Relative citations
use this revision unless a proof in this packet is indicated.

## 1. Regulator and question

Use the [full Wilson action (1)–(7)](../stage30_20261124/wilson/ward/current_and_ward.md),
blob **05529a8a27a14f7d99d927dc5f1daac5a51e85f5**.
Write $S=S_W/g^2+\lambda^T C D_W(m)\lambda/2$, so the
integrand is $e^{-S}$ times probability Haar and the
original charge-divided Berezin measure. Use periodic links
and spatial spin, antiperiodic true time and the signed
vacuum $Z_1$. Each oriented shift is a signed permutation
with orthogonal adjoint entries acting trivially on spin.
Thus the hypotheses on the shifts in the November
[WilsonFrame and lap_factor, lines 20–56](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56)
hold, blob **db71bd3e8cf38dc64154e75552717e434acbc64d**.
The single-direction scalar part is half the square of
the difference in the positive quadratic form. The three
transverse directions therefore leave the transfer scalar
part bounded below by $1+m$ for all the signs used below.

Keep [the joint limit](wilson_magnetic_cells_target_dec23.md),
blob **cf35917acbf186b68d44028175e6e73f881dfe52**.
For integers $j\to\infty$ use
$$
 N=36\cdot3^{6j},\qquad b=3^{5j},\qquad a=1/(36b),\qquad
 d=3^{\lfloor\sqrt j\rfloor},\qquad \beta=4/g^2=4\log N .
$$
The short periods are $N$, with designated spatial period
$L$ in $x$. Use cubes $L=N$ under $Z_2/Z_1\le2$, or
[the long cylinders §1](wilson_electric_cylinder_dec23.md),
blob **91a1fc1746c063e6edbc2cfc95dd08a2c182e070**, with
$L$ a sufficiently large multiple of $N$ uniformly for
$|m|\le1/2592$. Use the same mass cap on the cube.
Here $Z_2$ adds the antiperiodic spin on $x$.

The [six-clover limit (1)–(2)](wilson_magnetic_cells_dec23.md),
blob **933a010f268729113d76175ab92fea0cc43c48b1**,
and [density (1)](wilson_magnetic_density_dec23.md),
blob **f41b820e35bf23e8c1509c7b74b959438f2bb629**,
give the contact tensor $\mathcal J(\Phi)$ and the
test seminorm $\mathcal T(\Phi)$ for a smooth joint
compactly supported position test $\Phi$. Use their
$k$ equations, $l$ ordinary gluinos and $n$ clovers with
respective weights $a^{3/2},a^{5/2},a^2/g$ in each
site sum. Retain their equation–equation subtraction.
Use the actual time-first interleaved ternary paths on
both odd tags and the $x,y,z$, then time paths on the
six clovers. Each transport ends in the frame at its
cell's lower corner. Keep the same observation $W$ of
up to $N^{B_0}$ distinct positive terminal edge products
and the Fourier norm $\mathcal A_s$ of density §1, for
fixed $B_0$ and integer $s\ge0$. Denote by $H$ a density
in those arguments relative to product probability Haar
and divided by $Z_1$. All insertion numbers and physical
support boxes are fixed.

## 2. The missing insertion

Use the geometric lift of
[ordered edges (1)–(7)](../overlap_adjoint_20261205/ordered_physical_edge_equations.md),
blob **1e77f5a6ad3302cd3fa3fa78e171d5c94c016b5f**,
now on the Wilson links. For an edge $e=h_1\cdots h_b$
in the terminal grid, let $P_j$ be the product of its
first $j$ fine links, $P_0=1$. A real anti-Hermitian
color $v$ at the initial corner generates the derivative
$X_h(v)$ by $U_h\mapsto e^{t v}U_h$ at $t=0$. Then
$$
 L_e(v)=\frac1b\sum_{\substack{1\le j\le b\\
                   \text{fine bonds of }e}}
                  X_{h_j}(\operatorname{Ad}_{P_{j-1}^{-1}}v),
 \qquad
 L_e(v)S=\frac{L_e(v)S_W}{g^2}
                +\frac12\lambda^T C(L_e(v)D_W)\lambda .             \tag{1}
$$
The prefix omits its differentiated bond. Thus each
summand is divergence free and differentiates the
whole $W_e$ by left multiplication by $v$, while all
other terminal products stay fixed. Every edge used
in (1) can be included in $W$. Take these edges in
a fixed physical box, with arbitrary repetitions.

Transposing the derivative of an **entire** tagged
density differentiates its observational test. This
alone does not control even the second moment of the
action derivative (1) with the row and subtraction
factors held outside. In particular the same-bond
Hessian and the equation contacts with the two fermion
rows in (1) need actual estimates. The problem is to
compute every fixed ordered product of (1) at its
first even contact order with the original tagged
coefficient present. Keep both pieces also in the
bounds preceding their addition. Test the inserted
identities on singular fine matrices and against all
terminal Fourier coefficients. Require technical
review and a distinct review against the unchanged
ledger. No mass choice, continuum current or grade
is assumed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
