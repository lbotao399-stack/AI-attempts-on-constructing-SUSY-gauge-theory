# A polynomial complex coupling domain for the complete physical Wilson sources

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root`.  
Task: original Wilson B08, Issue 149, under Issues 104 and 15.  
Scientific parent: PR 166 at `1dec137e4844d857daa04947614ccaa66dc733da`.

## 1. Original theory and statement

Retain the original compact SU(2) Wilson law, all adjoint Majorana
variables, the physical Gauss constraint, periodic space and
antiperiodic gluino time. The canonical currents, both original
readouts and all four spinor outputs are unchanged. Assume

\[
 |m|\le\frac1{2592},\qquad \beta=\frac4{g^2}\ge4,
 \qquad 3\mid N,\quad N\ge36,\quad t=\frac N3.
 \tag{1}
\]

The original normalized state and the previously established real
quantity b are

\[
\begin{aligned}
 T&=K_\beta^{1/2}v_\beta F_m^{\rm can}K_\beta^{1/2},
 &\rho&=T^N/Z_m,\\
 b&=\beta+\frac1N\log\frac{Z_{\rm abs}}{Z_m},
 &\beta\le b&\le\beta+\frac6{N(1+m)}
               +\frac{12N^3\max(0,-m)}{1+m}.
\end{aligned}                                                     \tag{2}
\]

Every quantity on the right is evaluated at the fixed real base
(m, beta). In particular b is not analytically continued or
differentiated below. Write z and w for the complex mass and coupling
increments, respectively. On the closed product of disks

\[
 |z|\le\frac{1+m}{768N^4},\qquad
 |w|\le\frac{\beta}{16384N^4b},                         \tag{3}
\]

the **original physical partition** obeys

\[
\boxed{
 \left|\frac{Z(m+z,\beta+w)}{Z(m,\beta)}-1\right|
 \le\frac{62}{225},\qquad
 |Z(m+z,\beta+w)|\ge\frac{163}{225}Z(m,\beta).}
\tag{4}
\]

Every finite coefficient of the complete physical source functional,
including coincident contacts and every mass-source degree, is
holomorphic on a neighborhood of (3). For the complete original
currents there is also the uniform bound

\[
\boxed{
 \max_{i=1,2}\{|c_i(m+z,\beta+w)|,
 |s_i(m+z,\beta+w)|,|\tau_i(m+z,\beta+w)|\}
 \le2^{29}N^5\left(\frac b\beta\right)^2.}
\tag{5}
\]

Let p and q be arbitrary nonnegative integer derivative orders in
mass and coupling. Cauchy's formula consequently gives

\[
\boxed{\begin{aligned}
 \max_{i=1,2}\{|\partial_m^p\partial_\beta^q c_i|,
 |\partial_m^p\partial_\beta^q s_i|,
 |\partial_m^p\partial_\beta^q\tau_i|\}
 &\le2^{29}p!q!N^5\left(\frac b\beta\right)^2
 \left(\frac{768N^4}{1+m}\right)^p
 \left(\frac{16384N^4b}{\beta}\right)^q.
\end{aligned}}                                                    \tag{6}
\]

For p+q at least one, the complete connected vacuum responses satisfy

\[
\boxed{
 |\partial_m^p\partial_\beta^q\log Z|
 \le\frac{62}{163}p!q!
 \left(\frac{768N^4}{1+m}\right)^p
 \left(\frac{16384N^4b}{\beta}\right)^q.}
\tag{7}
\]

For an explicit bound using only N, the signed cap and beta at least
four give

\[
 \frac b\beta
 \le1+\frac{3888}{2591N}+\frac{3N^3}{2591}
 \le\frac{6482}{2591}N^3<3N^3,\qquad
 \frac{768}{1+m}\le\frac{1990656}{2591}<769.
 \tag{7a}
\]

Thus (3) contains the entire closed product of disks
\(|z|\le1/(769N^4)\),
\(|w|\le1/(49152N^7)\), uniformly on the full signed cap.
In particular the right side of (6) is bounded by
\(9\,2^{29}p!q!\,769^p49152^q N^{11+4p+7q}\).

These prices are polynomial in N at every fixed order throughout the
**full signed mass cap**. The mass-only partition disk was
already proved in PR 93. Direct absolute-Pfaffian reweighting also
already gives a coupling disk, but its radius can lose an exponential
in N to the fourth power on the negative part of this cap. The new
step is a polynomial coupling radius in the original physical
normalization, together with complete current bounds on it. This is
not a determinant lower bound or an actual critical-trajectory theorem.

## 2. The full kinetic ratio, without a complex half-root

For every SU(2) label l equal to 0,1,2,..., the original one-bond
kinetic eigenvalue is

\[
 \lambda_l(\beta)=\frac{2e^{-\beta}I_{l+1}(\beta)}\beta
 =e^{-\beta}\left(\frac\beta2\right)^l
   \sum_{k=0}^{\infty}
   \frac{(\beta^2/4)^k}{k!(k+l+1)!}.                 \tag{8}
\]

Here I is the modified Bessel function already used in the original
transfer construction. Its Poisson integral and derivative identity,
[NIST equation 10.32.2](https://dlmf.nist.gov/10.32.E2) and
[equation 10.29.2](https://dlmf.nist.gov/10.29.E2),
give

\[
\begin{aligned}
 I_n(\beta)
 &=\frac{(\beta/2)^n}{\sqrt\pi\,\Gamma(n+1/2)}
   \int_{-1}^{1}e^{\beta u}(1-u^2)^{n-1/2}\,du,\\
 \frac{I_{n+1}(\beta)}{I_n(\beta)}
 &=\frac{\int_{-1}^{1}u e^{\beta u}(1-u^2)^{n-1/2}\,du}
          {\int_{-1}^{1}e^{\beta u}(1-u^2)^{n-1/2}\,du}
 \quad\text{and therefore}\quad
 0<\frac{I_{n+1}(\beta)}{I_n(\beta)}<1.
\end{aligned}                                                     \tag{9}
\]

The integral numerator is positive after pairing u with minus u;
strict upper boundedness follows because u is strictly below one on
the integration interval. Thus, for real beta greater than zero,

\[
 \partial_\beta\log\lambda_l
 =-1+\frac l\beta+\frac{I_{l+2}(\beta)}{I_{l+1}(\beta)}
 \le\frac l\beta.                                      \tag{10}
\]

For every nonnegative r and every complex w with modulus at most r,
positivity of every coefficient of the series in (8) gives

\[
\begin{aligned}
 \left|\frac{\lambda_l(\beta+w)}{\lambda_l(\beta)}\right|
 &\le e^{r-\operatorname{Re}w}
        \frac{\lambda_l(\beta+r)}{\lambda_l(\beta)}\\
 &\le e^{2r}(1+r/\beta)^l
 \le e^{2r}e^{rl/\beta}.
\end{aligned}                                                     \tag{11}
\]

All labels remain. Introduce the full normal kinetic ratio
\(R_w=K_{\beta+w}/K_\beta\) by this complete commuting Casimir
functional calculus; the notation means the spectral ratio, not a
bounded inverse physical transfer. Let the sum in the next formula
range over **all** 3N cubed spatial bonds, with each l denoting its
complete Casimir label. Equation (11) implies

\[
 |R_w|\le e^{6N^3r}\exp\left(\frac r\beta\sum l\right).
 \tag{12}
\]

The full-physical moment theorem in the
[preceding current response proof](sources/polynomial_full_current_response.md)
states, at every positive integer order p,

\[
 \operatorname{Tr}\rho(l+1)^p\le3(5pb)^p.
 \tag{13}
\]

The bond Casimirs commute with one another and with the physical
constraint. The scalar triangle inequality in their full joint
spectral measure gives

\[
 \left[\operatorname{Tr}\rho\left(\sum l\right)^p\right]^{1/p}
 \le45pN^3b.
\]

Since p to the power p divided by p factorial is at most 3 to the
power p, summing the positive exponential series proves, whenever
135N cubed b times s is strictly below one,

\[
 \operatorname{Tr}\rho e^{s\sum l}
 \le\frac1{1-135N^3bs}.                               \tag{14}
\]

For completeness, the factorial inequality follows from
\(\log(p!)\ge\int_1^p\log u\,du=p\log p-p+1\)
and e less than three. No finite representation restriction enters
(8)--(14). The factorial decay of (8) also makes
\(R_w K_\beta^{1/2}\) bounded on each fixed parameter disk;
the sandwiched factors below have their ordinary trace-class closures.

## 3. Exact ordered partition factorization at the real base

The balanced complete mass polynomial proved in
[the companion all-order mass theorem](../response/all_order_full_current_mass_jets.md)
has operator norm at most
\((1+|z|/(1+m))^{6N^3}\) on each density slice. It retains both
pairing endpoints and every complementary exterior degree. The full
spatial Wilson weight has 3N cubed plaquettes, each action in [0,2],
so its complex coupling ratio has modulus at most
\(e^{6N^3|w|}\).

For this ordered factorization use the original real positive density
\(M=v_\beta F_m^{\rm can}\), its real factor
\(A=K_\beta^{1/2}M^{1/2}\), and its density-centered transfer
\(T_s=A^\dagger A\). Then

\[
 T=AA^\dagger,
 \qquad A=U T_s^{1/2}=T^{1/2}U,
 \qquad UT_sU^\dagger=T.                               \tag{15}
\]

These are the real polar decomposition identities. At fixed finite N,
M is boundedly invertible on the signed cap and K has positive
eigenvalues with dense range. Thus U is unitary on the complete
physical space. It is used only at the fixed real base; there is no
complex square root or derivative of U.

Define Q by the exact ordered identity
\(v_{\beta+w}F_{m+z}^{\rm can}=M^{1/2}Q M^{1/2}\).
Balancing with M rather than the nonselfadjoint canonical factor
changes the middle matrix only by a real unitary. Consequently

\[
 \|Q\|\le
  \left(1+\frac{|z|}{1+m}\right)^{6N^3}e^{6N^3|w|}.
 \tag{16}
\]

Q need not commute with M, K, T or R. Direct cyclic composition,
followed by the fixed unitary in (15), gives the exact identities

\[
\begin{aligned}
 Z(m+z,\beta+w)
 &=\operatorname{Tr}[(A^\dagger R_w A Q)^N]\\
 &=\operatorname{Tr}
   [(T_s^{1/2}U^\dagger R_wU T_s^{1/2}Q)^N]\\
 &=\operatorname{Tr}
   [(T^{1/2}R_wT^{1/2}UQU^\dagger)^N].
\end{aligned}                                                     \tag{17}
\]

Every trace is the original period-N physical trace. The last
conjugation is essential: it retains the electric moments in precisely
the state rho from (2), without asserting that Q commutes with a
density half.

For the unbounded normal R, choose its unitary spectral phase to be
one at zeros. Schatten Holder applied to the two factors containing
its absolute-value half, and then the
[Araki--Lieb--Thirring trace inequality](https://doi.org/10.1007/BF01045887),
give

\[
\begin{aligned}
 \|T^{1/2}R_wT^{1/2}\|_N^N
 &\le\operatorname{Tr}(T^{1/2}|R_w|T^{1/2})^N\\
 &\le\operatorname{Tr}(T^N|R_w|^N).
\end{aligned}                                                     \tag{18}
\]

Only the phase and absolute value of R commute; neither is commuted
through T. Equations (12)--(14) justify the trace-class domains.

Use temporarily the larger, closed product of disks

\[
 |z|\le\frac{1+m}{48N^4},\qquad
 |w|\le r=\frac\beta{1024N^4b}.                        \tag{19}
\]

Apply Holder with N factors to (17), use (16)--(18), and divide by
the unchanged real physical Z. The exact bound is

\[
\begin{aligned}
 \frac{|Z(m+z,\beta+w)|}{Z(m,\beta)}
 &\le
 \left(1+\frac{|z|}{1+m}\right)^{6N^4}
 e^{12N^4r}\frac1{1-135N^4br/\beta}\\
 &<\frac87\,\frac{256}{253}\,\frac{1024}{889}<2.
\end{aligned}                                                     \tag{20}
\]

The first scalar factor uses e to the power one eighth less than
8/7. The second uses b at least beta and
\(e^{3/256}\le(1-3/256)^{-1}=256/253\).
The last denominator is strictly positive. All inequalities are on
the complete signed cap, without an absolute-Pfaffian ratio as a
remaining multiplicative price.

## 4. A zero-free physical product of disks and complete connected responses

The finite-regulator original partition is a full Grassmann
polynomial integrated against compact Wilson exponentials; it is
entire in both mass and coupling. Its ratio to the real Z equals
one at the origin. Multivariate Cauchy applied to (20) bounds every
Taylor coefficient in the normalized variables of (19) by two.
On the product of disks reduced by the factor sixteen, the sum of
all nonconstant monomials is therefore at most

\[
 2\left[\left(\sum_{k=0}^{\infty}16^{-k}\right)^2-1\right]
 =2\left[\left(\frac{16}{15}\right)^2-1\right]
 =\frac{62}{225}.                                      \tag{21}
\]

This proves (3)--(4), including its boundary. The logarithm that
vanishes at the real base is single valued there and satisfies

\[
 \left|\log\frac{Z(m+z,\beta+w)}{Z(m,\beta)}\right|
 \le\frac{62/225}{1-62/225}=\frac{62}{163}.              \tag{22}
\]

Cauchy's formula for (22) is exactly (7). Since the entire complete
source polynomial was retained before normalization, its logarithmic
coefficients include all noncommuting time orders and every connected
normalization subtraction. This assertion is about all finite source
coefficients; (7) gives the explicit bound for the vacuum mass and
coupling derivatives and does not assert one order-independent bound
for an arbitrary source functional.

## 5. Every current on the same period-N trace

The complete canonical electric primitive in the mass theorem has
unbounded terms J times the complex density transfer, or the complex
density transfer times the creator adjoint of J. Here J is precisely
the original color-contracted outgoing-plus-incoming derivative, not
a replacement current. It commutes with every complete bond Casimir
and hence with R. The preceding physical moment theorem gives

\[
 \max\{\|J\|_{\rho,4N},\|J^\dagger\|_{\rho,4N}\}
 \le120Nb.                                               \tag{23}
\]

The moment notation means
\(\|B\|_{\rho,k}=(\operatorname{Tr}\rho|B|^k)^{1/k}\).
It is used only for these explicitly controlled moments; no triangle
inequality for arbitrary noncommuting weighted products is assumed.
Equations (12)--(14), on (19), give

\[
 \operatorname{Tr}\rho|R_w|^{4N}
 \le\frac{e^{24N^4r}}{1-540N^4br/\beta}
 \le\frac{128}{125}\frac{256}{121}
 =\frac{32768}{15125}<3.                                \tag{24}
\]

Since J and the full normal R commute, Cauchy--Schwarz in their
positive joint absolute-value spectral measure yields, in both
adjoint orders,

\[
 \|JR_w\|_{\rho,2N}
 \le\|J\|_{\rho,4N}\|R_w\|_{\rho,4N}
 <120Nb\,3^{1/(4N)}.                                   \tag{25}
\]

Without J the corresponding factor is at most
\(3^{1/(4N)}\). No commutation with rho is needed.

For clarity, keep the real kinetic halves and put
\(T_{z,w}=K_\beta^{1/2}v_{\beta+w}F_{m+z}^{\rm can}
K_\beta^{1/2}\). Its exact real-base factorization is
\(T_{z,w}=T^{1/2}UQU^\dagger T^{1/2}\), so its bounded
middle factor has (16). Starting with the original two-strip trace
and its complete kinetic factor \(K_{\beta+w}=K_\beta R_w\),
cyclic composition gives, for each original translate u,

\[
 -\frac1{N^3Z(m+z,\beta+w)}
 \operatorname{Tr}_{\rm physical}\!\left[
 (T_{z,w}R_w)^{N-u-1}
 (\text{probe one-density primitive}_{z,w}R_w)
 (T_{z,w}R_w)^{u-1}
 (\text{sink one-density primitive}_{z,w}R_w)
 \right].
 \tag{25a}
\]

This is exactly the pinned preceding response theorem's equation
(15), after replacing each complete K by \(K_\beta R_w\)
and keeping the two real kinetic halves at each density. The sum
\((N-u-1)+(u-1)+1+1=N\) counts both **N total density factors
and N complete kinetic ratios**. The full source identities follow
because the canonical annihilators and each incident color derivative
commute with \(K_\beta^{1/2}\) and R. In particular their electric
one-density primitives are

\[
\begin{aligned}
 \frac1{\beta+w}\sum_j\{D_i^j,c^jT_{z,w}\}
 &=\frac1{\beta+w}
   \left[2JT_{z,w}-\sum_jc^j[D_i^j,T_{z,w}]\right],\\
 \frac1{\beta+w}\sum_j\{D_i^j,T_{z,w}c^{j\dagger}\}
 &=\frac1{\beta+w}
   \left[-2T_{z,w}J^\dagger
                     +\sum_j[D_i^j,T_{z,w}]c^{j\dagger}\right].
\end{aligned}
 \tag{25b}
\]

The incident derivative D and contracted J have their original
meanings in the pinned current theorem. Braces denote the sum of
the two ordered products. Both temporal neighbors and all four
clover leaves are included; every density in both formulas has
the same complex arguments. The reflected probe is the holomorphic
continuation of its real kernel, equivalently the adjoint at the
conjugate parameters, not the adjoint at the same complex parameters.
Local sources omit the spatial average in (25a); the original sink
sum is restored at the end.

An annihilator primitive \(JT_{z,w}R_w\) puts J at its preceding
kinetic boundary, where it combines with that boundary's R.
A creator primitive \(T_{z,w}J^\dagger R_w\) puts its adjoint at
the following boundary. A bounded source stays in its actual middle
factor. There are N boundaries; each owns the two adjacent density
half-steps. Assign the right adjacent half to an R J term, the left
adjacent half to a creator term, and either one to an R without a
current. These N assigned halves are disjoint: the first and second
halves of any density belong to its preceding and following
boundaries respectively. The original separated current strips
exclude two independent current primitives at one boundary.

Apply the trace inequality as in (18) to each assigned half at
Schatten exponent 2N. The N unused halves have the same exponent;
all bounded middle factors stay in their original order. The total
reciprocal exponent is 2N divided by 2N, hence one. The partition
factors multiply to exactly Z(m,beta), and the N ratio moment factors
multiply to at most the square root of three. There is no shorter
temporal partition, missing heat interval or physical inverse.

The full complex gauge-density derivative costs
\(16/(1+m)\) per two-bond direction, rather than the real-mass
constant twelve. Both differentiated pairing endpoints are retained.
After every electric and magnetic plane, all four spinor rows and
the original Clifford contractions, the one-current budget is

\[
\begin{aligned}
 \frac{24}{|\beta+w|}(120Nb)
 +\frac{168}{\sqrt{1+m}}
 +\frac{576}{|\beta+w|(1+m)^{3/2}}
 &\le5760N\frac b\beta+1488\\
 &\le2^{13}N\frac b\beta.
\end{aligned}                                                     \tag{26}
\]

Here \(|\beta+w|\ge\beta/2\), \(1+m\ge1/2\), and b at
least beta suffice. Each current-bearing density has exactly the
same mass and spatial-weight factor as its replaced density. Thus
there are still N such factors. The original spatial sink sum costs
N cubed; its centered temporal difference has total absolute
coefficient one. Both scalar readouts are full spinor contractions
with I or gamma zero, so they add no extra spinor count. The exact
identity \(T_0=(\gamma_0\chi-S_0)/2\) gives the same budget for
T zero itself, without changing its normalization.

Consequently, on the larger disks (19), each complete unnormalized
current amplitude divided by the real Z is bounded by

\[
 2^{26}N^5\left(\frac b\beta\right)^2
 \left(1+\frac{|z|}{1+m}\right)^{6N^4}
 e^{6N^4r}\sqrt3.                                      \tag{27}
\]

On (3), divide by (4). The remaining scalar constant is strictly
less than
\((8/7)(512/509)\,2\,(225/163)<8\).
This proves (5), and Cauchy's formula gives every mixed derivative
in (6), including all parameter dependence of the temporal clovers,
canonical sources, gauge density, kinetic factors and normalization.

## 6. Original Ward products and the precise remaining gap

The complete strip Ward identity remains holomorphic on (3):

\[
 b_i(m+z,\beta+w)=-s_i(m+z,\beta+w)
                   -(m+z)c_i(m+z,\beta+w).
\]

It retains the full cubic defect and contacts. Every mixed derivative,
evaluated at the real base (m,beta), is therefore

\[
 \partial_m^p\partial_\beta^q b_i
 =-\partial_m^p\partial_\beta^q s_i
  -m\partial_m^p\partial_\beta^q c_i
  -p\partial_m^{p-1}\partial_\beta^q c_i,                \tag{28}
\]

with the last term zero when p is zero. In particular the explicit
mass derivative and all coupling derivatives of the full defect
remain. Cauchy applied to the products in (5) also proves

\[
\begin{aligned}
 |\partial_m^p\partial_\beta^q(c_1\tau_2-c_2\tau_1)|,
 \quad |\partial_m^p\partial_\beta^q(s_2\tau_1-s_1\tau_2)|
 \ \le 2^{59}p!q!N^{10}\left(\frac b\beta\right)^4
 \left(\frac{768N^4}{1+m}\right)^p
 \left(\frac{16384N^4b}{\beta}\right)^q.
\end{aligned}                                                     \tag{29}
\]

Each amplitude is a complete independent integrated history. A
product of amplitudes is not replaced by a shared-history integral.
The original Ward mass is exactly
\((s_2\tau_1-s_1\tau_2)/(c_1\tau_2-c_2\tau_1)\),
with no additional factor two. The common partition cancels from
this quotient; (4) is not a new determinant-margin gate.

At the required running coupling, substitute exactly
\(\beta_N=4\log N/K_0\) where \(\log N\ge K_0\).
The estimates apply at every real mass in the signed cap and do not
require a selected regular interval. They do **not** ensure that a
Ward root remains in that cap, that the actual determinant has an
absolute lower bound at a root, or that the full renormalized source
hierarchy is controlled on a compatible interacting trajectory.
They therefore do not by themselves close B08.2.2, B08.3 or B08.5.

## 7. Verification and attribution

The proof uses complete finite-volume operator identities, the full
character moment theorem, the positive Bessel integral and the
operator trace inequality cited above. The companion exact verifier
checks noncommuting trace placement, complete finite source and
mixed-parameter identities, and the rational constants; it does not
constitute a proof for arbitrary physical volume. The mass companion
also checks every half-step boundary assignment. All physical
characters, source degrees and spinor rows remain in the analytic
argument. Source files are byte-pinned in `source_registry.json`.
Separate internal AI review is recorded with the submitted hashes;
no external human refereeing or formal verification is claimed.
