# Every mass derivative of the complete physical currents, with polynomial prices

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.  
Task: original Wilson B08, Issue 149 continuation, under Issues 104 and 15.  
Scientific parent: PR 166 at `1dec137e4844d857daa04947614ccaa66dc733da`.

## 1. Statement, imported facts and unchanged physical source

Retain the original compact SU(2) Wilson law, every adjoint Majorana
variable, the physical Gauss constraint, periodic space and
antiperiodic gluino time. The original readouts are \(c_i,s_i,\tau_i\),
with both original scalar contractions and all four spinor outputs.
As in the preceding full-current theorem, assume

\[
 |m|\le\frac1{2592},\qquad \beta=\frac4{g^2}\ge4,
 \qquad 3\mid N,\quad N\ge36,\quad t=\frac N3.
 \tag{1}
\]

Keep the same original positive partition and existing quantity

\[
\begin{aligned}
b&=\beta+\frac1N\log\frac{Z_{\rm abs}}{Z_m},\\
\beta\le b&\le\beta+\frac6{N(1+m)}
             +\frac{12N^3\max(0,-m)}{1+m}.
\end{aligned}                                                     \tag{2}
\]

The second line is the proved signed-mass comparison, not an additional
sign hypothesis. All quantities in (2) are evaluated at the fixed real
base mass m. The gauge coupling stays fixed in every mass derivative.

The new result is the complete complex-current bound

\[
\boxed{
 \max_{i=1,2}\{|c_i(m+z)|,|s_i(m+z)|,|\tau_i(m+z)|\}
 \le 2^{23}N^5\left(\frac b\beta\right)^2,
 \qquad |z|\le\frac{1+m}{48N^4}.}
\tag{3}
\]

In particular, for every integer \(k\ge0\),

\[
\boxed{
 \max_{i=1,2}\{|\partial_m^k c_i|,|\partial_m^k s_i|,
                         |\partial_m^k\tau_i|\}
 \le2^{23}k!\,N^5
       \left(\frac{48N^4}{1+m}\right)^k
       \left(\frac b\beta\right)^2.}
\tag{4}
\]

Every original source coefficient, time placement, mass mark and
normalization derivative is included. The price is polynomial in N
at each stated order, after (2), and its order dependence is explicit.
The real first-response theorem has sharper constants for its first
two orders. The new statement is a common complex domain and every
higher mass order for the actual complete currents.

The zero-free partition disk itself is **an imported result**:
[PR93 local mass sources, equations (13)--(17)](sources/local_mass_sources.md)
already proves

\[
 \left|\frac{Z_{m+z}}{Z_m}-1\right|
 \le\left(1+\frac{|z|}{1+m}\right)^{6N^4}-1.
\tag{5}
\]

That proof retains every mass-source degree, coincident contact and
noncommuting time order. The new step here is to bound the complete
electric current on this disk without an exponential spatial-volume
price or a shorter-period partition. Equation (5) and the previous
full-source analyticity are not credited again.

Neither (3) nor (4) is relative to the actual value of \(c_2\) or
the Ward determinant. These estimates do not close B08.2.2, identify
a critical mass, establish a physical residual limit or construct a
compatible interacting trajectory.

## 2. Full holomorphic slice density relative to the real base

Use the original full canonical factors

\[
 F_m^{\rm can}=E G_m E^\dagger=L L^\dagger,\qquad
 E=e^{-c^T A_{\rm can}c/2},\qquad
 G_m=\det B_m\,\Gamma(B_m^{-1}),\qquad
 L=E G_m^{1/2}.
\tag{6}
\]

Here L is the already used real-base factor, not a square root at a
complex mass. The original spatial matrix satisfies
\(B_m\ge(1+m)I\), and \(B_{m+z}=B_m+zI\).
The pairing factor E is independent of the mass. In the complete
occupied-degree block, G is the fixed complementary-exterior form of
the spatial matrix; hence it is a matrix polynomial even at singular
complex spatial matrices. No background inverse is used there.

Balancing this complete polynomial at the real base gives, for every
complex z,

\[
 \left\|L^{-1}F_{m+z}^{\rm can}L^{-\dagger}\right\|
 =\left\|G_m^{-1/2}G_{m+z}G_m^{-1/2}\right\|
 \le\left(1+\frac{|z|}{1+m}\right)^{6N^3}.
\tag{7}
\]

Indeed each complementary exterior block is an exterior power of
\(I+zB_m^{-T}\). Its eigenvalues are products of the factors
\(1+z/\lambda\) over all unoccupied modes, where every
\(\lambda\ge1+m\). All occupation degrees, including zero and full
occupation, are retained. This proves (7) on the entire Fock space.

The canonical source map remains exactly
\(c_I F_{m+z}^{\rm can}c_J^\dagger\) with the complete original
coherent ordering. The real-base conjugation identity is
\(G_m^{-1/2}cG_m^{1/2}=B_m^{-1/2}c\); therefore a canonical row
costs at most \((1+m)^{-1/2}\) under the same balancing. A degree
\((|I|+|J|)\) source costs the corresponding full product of row
norms, multiplied by (7). Coincident contractions are performed in
the complete source polynomial before this bound. In particular,
the calculation does not discard any high source or mass degree.

All mass-dependent hopping-field conversion factors have already
cancelled in this canonical map, as in the cited full-current theorem.
The complex-mass identity follows coefficientwise from the original
canonical Berezin polynomial; no mass-dependent scalar source factor
is frozen.

## 3. The full complex gauge-density mark

Keep the original two-bond color derivative
\(D_i^j=L_e^j+R_b^j\). Its two incident bonds satisfy the previously
proved one-particle bounds

\[
 \|D_i^jB_m\|_1\le8,
 \qquad \|D_i^j A_{\rm can}\|_1\le8.
\tag{8}
\]

Matrix trace norm means the sum of all singular values of the full
one-particle matrix. Equation (8) includes the two spinor positions
and both endpoint blocks. The exact source is
[the complete gauge-density theorem, equations (4)--(8)](sources/complete_gauge_density_response.md).

The exterior differentiation bound at complex mass follows directly
from the complete rank-one identity. A rank-one variation differentiates
the k-th exterior power as one creation operator, the exterior power
on one fewer mode, and one contraction operator. The product of those
two full row norms is its singular value. Sum over every singular value
of the complete balanced spatial variation to obtain

\[
\begin{aligned}
 &\left\|\left(\mathop{\bigwedge}\nolimits^k B_m^{-T/2}\right)
  D_i^j\!\left(\mathop{\bigwedge}\nolimits^k(B_m^T+zI)\right)
       \left(\mathop{\bigwedge}\nolimits^k B_m^{-T/2}\right)\right\|\\
 &\quad\le
 \left\|B_m^{-T/2}(D_i^jB_m)^TB_m^{-T/2}\right\|_1
 \left(1+\frac{|z|}{1+m}\right)^{k-1},\qquad k\ge1.
\end{aligned}
\tag{9}
\]

The derivative acts on the central exterior factor; its two balancing
factors are evaluated at the fixed real base. The degree-zero
derivative is zero. Applying (9) on every complementary degree at
once, through all \(6N^3\) modes, gives

\[
 \left\|G_m^{-1/2}(D_i^jG_{m+z})G_m^{-1/2}\right\|
 \le\frac8{1+m}
       \left(1+\frac{|z|}{1+m}\right)^{6N^3}.
\tag{10}
\]

The two pairing endpoint derivatives are also essential. They are
\(-c^T(D_i^jA_{\rm can})c/2\) and its adjoint, balanced at the
real base. Each has norm at most
\(\|D_i^jA_{\rm can}\|_1/[2(1+m)]\le4/(1+m)\), before the
factor in (7). This follows by retaining every two-mode singular-value
pair in the full annihilation pairing. Adding all three differentiated
factors in (6) proves

\[
\boxed{
 \left\|L^{-1}(D_i^jF_{m+z}^{\rm can})L^{-\dagger}\right\|
 \le\frac{16}{1+m}
       \left(1+\frac{|z|}{1+m}\right)^{6N^3}.}
\tag{11}
\]

The real-mass constant 12 is sharper, but its Hermitian cancellation
is not assumed at complex mass. Both differentiated pairing endpoints
are present in (11).

## 4. Every complex transfer factor remains on the same physical trace

Fix the real-base kinetic-centered transfer and its normalized state,

\[
 T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
 \rho=T^N/Z_m.
\tag{12}
\]

The original gauge convolution K and spatial Wilson weight v are
unchanged by z. Factor \(K^{1/2}v^{1/2}L\) through its real polar
decomposition. Equation (7) then writes the full complex transfer as
\(T^{1/2}\), a bounded physical middle factor, and \(T^{1/2}\).
The middle factor has norm at most the right side of (7).
Exactly the same fixed real factorization balances every coherent
source and the gauge derivative (11).

This uses the polar factor only at the fixed real base. It introduces
neither a complex square root of the density nor an inverse physical
transfer. Every complex shift and its derivatives remain in the exact
middle polynomial. No polar derivative is omitted by this choice of
representation.

The complete electric primitive is still

\[
\begin{aligned}
\frac1\beta\sum_j\{D_i^j,c^jT_{m+z}\}
 &=\frac1\beta\left[2JT_{m+z}
               -\sum_jc^j[D_i^j,T_{m+z}]\right],\\
\frac1\beta\sum_j\{D_i^j,T_{m+z}c^{j\dagger}\}
 &=\frac1\beta\left[-2T_{m+z}J^\dagger
               +\sum_j[D_i^j,T_{m+z}]c^{j\dagger}\right],
\qquad J=\sum_jc^jD_i^j.
\end{aligned}                                                     \tag{13}
\]

Braces mean the sum of the two ordered compositions. Both incident
bonds, both adjacent temporal convolutions, all four temporal clover
leaves and the creator sign remain. The original two-strip trace
factorization is polynomial in the mass and therefore holds at m+z
with the same boundary factors and exactly N full density steps.
Its complete displayed identity is
[the preceding theorem, section 3 and equation (15)](sources/polynomial_full_current_response.md).
At a complex mass the reflected probe is the holomorphic continuation
of its real-mass kernel. It is the adjoint of the kernel at the
conjugate mass, not the adjoint at the same complex mass. Formula (13)
keeps this distinction: every density still has the same argument m+z,
while the canonical creation operators retain their original adjoints.

The spatial gauge weight obeys \(|D_i^j\log v|\le4\beta\).
Equations (7), (11) and the full row bound show that the commutator
part of (13) has bounded middle price

\[
 \left[\frac{12}{\sqrt{1+m}}
       +\frac{48}{\beta(1+m)^{3/2}}\right]
 \left(1+\frac{|z|}{1+m}\right)^{6N^3}.
\tag{14}
\]

Summing the three electric planes, three magnetic planes and all four
squared spinor-output bounds as in the previous theorem gives electric
coefficient budget \(24/\beta\) and bounded budget

\[
 \frac{168}{\sqrt{1+m}}
       +\frac{576}{\beta(1+m)^{3/2}}.
\tag{15}
\]

Each primitive also has one copy of the factor in (7). Each Clifford
row costs at most 2, and each magnetic color row costs at most 2.
The two original scalar contractions are exact full-spinor pairings
with I or \(\gamma_0\); they add no further spinor factor. The
identity \(T_0=(\gamma_0\chi-S_0)/2\) gives (15) for T0 itself.

## 5. Half-step heat allocation with all N complex insertions present

The preceding full-physical moment theorem proves, for every integer
\(p\ge1\),

\[
 \max\{\operatorname{Tr}\rho|J|^p,
            \operatorname{Tr}\rho|J^\dagger|^p\}
 \le3^{p+1}(5pb)^p.
\tag{16}
\]

All compact characters remain in that estimate, including at a moment
order growing with N. Take \(p=2N\). Since \(3^{1/(2N)}<2\),

\[
 \max\{\|J\|_{\rho,2N},\|J^\dagger\|_{\rho,2N}\}
 \le60Nb.
\tag{17}
\]

The displayed moment notation has the same meaning as in the previous
theorem, \(\|A\|_{\rho,p}=(\operatorname{Tr}\rho|A|^p)^{1/p}\).
It is not asserted to be a norm on arbitrary noncommuting products.

The Araki--Lieb--Thirring inequality on the complete physical space
gives the exact half-step versions

\[
\begin{aligned}
 \|JT^{1/2}\|_{2N}^{2N}
 &=\operatorname{Tr}(T^{1/2}J^\dagger JT^{1/2})^N
 \le\operatorname{Tr}T^N|J|^{2N},\\
 \|T^{1/2}J\|_{2N}^{2N}
 &\le\operatorname{Tr}T^N|J^\dagger|^{2N}.
\end{aligned}                                                     \tag{18}
\]

This is the same primary operator trace inequality already cited and
checked in the preceding theorem, now at exponent N instead of 8.
Equation (16) supplies its trace-class domains.

There is an actual adjacent half-step for every unbounded J in (13):
the product \(JT_{m+z}\) begins with \(JT^{1/2}\), while its
adjoint order ends with \(T^{1/2}J^\dagger\). The bounded complex
middle factor follows that half-step and is not commuted through it.
The other current is in its original disjoint strip, so the two
assigned half-steps do not overlap. Bounded current terms use the
bounded-middle factorization directly. All N complex mass middle
factors remain in their original positions.

Apply Schatten Holder with exponent 2N to each assigned current
half-step, operator norm to each bounded middle factor, and exponent
\(N/a\) to each remaining heat segment \(T^a\). With two electric
ends the assigned total heat is 1 and the remaining total heat is
N-1. Therefore the sum of reciprocal exponents is exactly

\[
 \frac1{2N}+\frac1{2N}+\frac{N-1}{N}=1.
\tag{19}
\]

For one or no electric end the same calculation removes respectively
one or both assigned half-steps. All partition factors multiply to
exactly \(Z_m\). There is no shorter-period trace and no charged
space denominator. In particular, this argument does not require a
long empty arc between the many complex mass insertions.

Using \(1+m\ge1/2\), \(\beta\ge4\), \(b/\beta\ge1\),
and \(N\ge36\), the complete one-current budget is

\[
\begin{aligned}
 \frac{24}{\beta}(60Nb)
 +\frac{168}{\sqrt{1+m}}
 +\frac{576}{\beta(1+m)^{3/2}}
 &\le1440N\frac b\beta+912\\
 &\le2^{11}N\frac b\beta.
\end{aligned}                                                     \tag{20}
\]

There are N complete density steps, not N plus two: each current
primitive replaces its original source-bearing step. Multiplying the
two complete budgets, the N middle-factor bounds (7), and the spatial
sink sum consequently gives

\[
 \max_{i=1,2}\frac1{Z_m}
 \{|\widehat c_i(m+z)|,|\widehat s_i(m+z)|,
                              |\widehat\tau_i(m+z)|\}
 \le2^{22}N^5\left(\frac b\beta\right)^2
        \left(1+\frac{|z|}{1+m}\right)^{6N^4}.
\tag{21}
\]

Hats retain their original unnormalized-amplitude meaning. The two
centered-difference translates have total absolute coefficient one;
both original signs and both thermal orientations remain.

## 6. Original normalization, every mass order and the Ward defect

On the complete closed disk used in (3),

\[
 \left(1+\frac{|z|}{1+m}\right)^{6N^4}
 \le e^{1/8}<\frac87,
 \qquad |Z_{m+z}|\ge\frac67 Z_m.
\tag{22}
\]

The first strict inequality follows termwise from the exponential
series and the geometric series. The second is exactly (5).
Dividing (21) by the original complex partition proves the stronger
constant \((4/3)2^{22}\), and hence (3). All amplitudes are analytic
on a neighborhood of this closed disk: their original numerators are
complete finite mass polynomials, and (22) excludes a denominator
zero there. Cauchy's derivative formula on its boundary proves (4).
It differentiates the whole normalized physical function, so all
orders of the connected normalization subtraction are included.

The original complete strip identity is

\[
 T_{B_0}^{(4)}=-T_{\partial_0^cS_0}^{(4)}-mT_\chi^{(4)},
 \qquad b_i=-s_i-mc_i.
\tag{23}
\]

It holds holomorphically after clearing the original common partition,
by the same exact polynomial identity. Thus, with every contact and
the full cubic defect retained, for \(k\ge1\),

\[
 \partial_m^k b_i
 =-\partial_m^k s_i-m\partial_m^k c_i
                         -k\partial_m^{k-1}c_i.
\tag{24}
\]

The explicit last term is not omitted. Equations (4) and (24) supply
all these derivatives. They also bound the complete independent-copy
products defining the Ward numerator and determinant. For example,

\[
\begin{aligned}
 \delta&=c_1\tau_2-c_2\tau_1,\\
 |\partial_m^k\delta|
 &\le2^{47}k!\,N^{10}
       \left(\frac{48N^4}{1+m}\right)^k
       \left(\frac b\beta\right)^4.
\end{aligned}                                                     \tag{25}
\]

The same bound holds for the original numerator
\(s_2\tau_1-s_1\tau_2\). Each factor is still a separately integrated
complete physical amplitude; no shared-history substitution is used.
The common partition cancels from their final Ward quotient. No
additional partition-floor gate is introduced by (22).

At \(g_N^2=K_0/\log N\), substitute
\(\beta_N=4\log N/K_0\) wherever \(\log N\ge K_0\). The
displayed powers and logarithms remain exact. A small relative
current or determinant response would additionally require their
actual signal scale; (3)--(25) do not supply it. The prior positive
current Gram, the noncritical regular domains and the open actual
critical conditioning retain their separate logical roles.

## 7. Verification boundary

The companion verifier passes 869 exact declared checks. It checks
all 924 exterior-minor positions in a complete six-mode rank-one
identity; all 64 states, all seven mass-polynomial coefficients and
both pairing endpoints of a nonreal six-mode density; one complete
coherent word of every degree from 0 through 12; and all 36 canonical
contacts. A separate complete eight-state auxiliary fixture checks
all four spinor outputs, the holomorphic reflected source, every
coefficient of the thermal polynomials at periods 6 and 9, and exact
normalized mass coefficients through order 6. It also checks the
half-step trace inequality, the full normal kinetic-ratio source word
used by the companion coupling argument, and 135 complete temporal
orientation cases. Wrong same-complex-mass adjunction is detected.
All arithmetic is exact over rational real and imaginary numbers.

Those auxiliary periods are algebra checks, not simulations in the
theorem's physical period range. No compact gauge theory is replaced
by a representation cutoff or gauge quadrature. The arbitrary-volume,
full-character and every-order claims follow from the written bounds
and their immutable inputs, not from a finite list of checked orders.
Separate internal AI review is required. No new scoring subdivision,
external human refereeing or formal proof verification is claimed.
