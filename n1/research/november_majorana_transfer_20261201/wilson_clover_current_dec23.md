# The Wilson current response to local equations in all six planes

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, E09, E10 and E12.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [entire (1)–(2)](wilson_clover_entire_dec23.md)
through **ec41371576830a11abe59d29053bb1ff483fb211**.
We determine the bare current's local mixing coefficients
from physical contacts. The Ward mass prescription uses a
different, separated measurement.

## 1. The response map

Let $f$ be a fixed real smooth profile of compact support
with $\int f^2\,d^4X=1$. For increasing planes $p,q$
use $Y_p=F_p/g$. For spin matrices $A_{\mu q}$ form
the following column spinors with the original powers:
$$
 \begin{aligned}
 E_p(f)&=a^{3/2}\sum_{x\ {\rm sites}} f(ax)
                          Y_p(x)\cdot(D_W(m)\lambda)(x),\\
 J_\mu(A,f)&=a^{1/2}\sum_{x\ {\rm sites}} f(ax)
    \sum_{q\ {\rm planes}} A_{\mu q}\big[Y_q(x)\cdot\lambda(x)\big].
 \end{aligned}
$$
For the [actual current (4)–(5)](../stage30_20261124/wilson/ward/current_and_ward.md),
take $A_{\mu q}=\gamma^{\rho\sigma}\gamma_\mu$ at
$q=\rho\sigma$, using both orders in the original
half sum. In particular this is the integrated $S_\mu/g$
with engineering dimension $7/2$. Define the measured
spin matrix with the current **first** by
$R_{\mu p}=a^2\langle J_\mu(A,f) E_p(f)^T\rangle C$.
Exactly at finite cutoff,
$$
 \boxed{\begin{aligned}
 R_{\mu p}&=A_{\mu p}\,H_p,\qquad
 H_p=a^4\sum_{x\ {\rm sites}} f(ax)^2\langle |Y_p(x)|^2\rangle,\\
 \sup_{\substack{p\ {\rm planes}\\ |m|\le1/2592}}
                |H_p-3\kappa|&\longrightarrow0 .
 \end{aligned}}                                                     \tag{1}
$$
Indeed the mixed field-order contraction is
$C^{-1}$ at the common site. Reversing the order
contributes $-(C^{-1})^T=C^{-1}$. Equivalently
$D_W^{-1} C^{-1}D_W^T=C^{-1}$ at invertible fields,
and the identity after vacuum multiplication extends
by the equation polynomial. This supplies the scale
$a^2 a^{1/2}a^{3/2}=a^4$.

For different planes choose a spatial axis appearing
in just one. Reflect it through the common site.
On spinors the matrix $\mathrm i\gamma_i\gamma_5$
for this axis preserves $C$, has determinant one and
conjugates just $\gamma_i$ to its negative by
[the reflection proof (6)](../stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md),
blob **559730c22753e2559903b381b06d4f3cdb5af2f7**,
with the indicated axis. The seam in time is unchanged,
and the site permutation has even determinant on the
twelve components. The action, divisor and product Haar
law are invariant. Reflection permutes the four leaves,
changing the sign on exactly one of the two planes.
Hence each off-diagonal expectation vanishes. This
argument concerns a single site in the contact sum
and does not require symmetric $f$. The last line of
(1) follows from entire (2) with scalar profile $f^2$.

Thus the inverse is $A_{\mu p}=R_{\mu p}/H_p$ with
$\|H_p^{-1}\|\le2/(3\kappa)$ eventually. This is an
inverse for measured local coefficients, with no choice
of normalization for a renormalized operator. For the
actual current each matrix $\gamma^\rho\gamma^\sigma\gamma_\mu$
is unitary in the Euclidean metric. In particular the
unmultiplied response has operator norm at least
$3\kappa/(2a^2)$ eventually in **every** plane.

## 2. Two temporal currents

Use the original [$T_0,S_0$ and $\chi^E,\chi^B$](../team_20261124/b08/README.md),
blob **d816ea77ee0583dfcd8c400ff978b31adf7b27d1**.
For the linear combination $z_S S_0/g+z_T T_0/g$ the
two responses for $1\le i<j\le3$ are
$$
 \begin{aligned}
     R_{0,ij}&=z_S H_{ij}\gamma_0\gamma_i\gamma_j,\\
     R_{0,0i}&=(z_T-z_S)H_{0i}\gamma_i .
 \end{aligned}                                                       \tag{2}
$$
Indeed $\gamma_0\gamma_i\gamma_0=-\gamma_i$, and a
spatial bivector commutes with $\gamma_0$. Taking the
trace against each displayed unitary's adjoint divided
by four gives the two scalar coordinates. In magnetic,
electric order the matrix from $(z_S,z_T)$ has rows
$(H_{ij},0)$ and $(-H_{0i},H_{0i})$.
Its determinant tends uniformly to $9\kappa^2$.
In particular boundedness of both unmultiplied local
responses without counterterms forces
$|z_S|+|z_T|\le C a^2$ by (1)–(2). This is a necessary
local subtraction test, even for mass-dependent mixing.
It does not determine the mixing needed for conservation.

For any fixed list with $r$ physical currents and
other fields of entire (1), use the same coefficient
formula with these ordinary spin matrices and multiply
the original reading by $a^{2r}$. This gives its leading
coefficient at power $a^{-2r}$, zero when the pairing
test fails. At fixed links the precise mixed factor to
remove, if one wants no contractions with the equations,
is the mixed source exponential of entire §1 with the
current columns multiplied by $a^{-2}$. Multiplying by
its inverse **before gauge integration** cancels those
entries in every order. The products of diagonal means
alone give no such identity at finite spacing.

## 3. Additional readings on the signed mass window

On [the smaller mass window](wilson_clover_target_dec23.md)
the same computation includes the row polar factor $P$
in either test. For the two types $Y,P$ at each plane
the measured two by two matrix now tends to
[planes (1)](wilson_clover_planes_dec23.md) with error
$C\beta^{-1/60}$ by mixed (1) and quadrature.
Off-plane entries vanish by the same reflection, since
the positive square root is unchanged under plane signs.
The inverse exists eventually with norm at most twice
the inverse least eigenvalue of that limiting matrix.
Thus nonlinear local test rows and linear ones are
distinguishable even when their planes coincide.
The joint leading coefficients here also allow arbitrary
fixed graph observations as in [limits (1)–(2)](wilson_clover_limits_dec23.md).

For an even list of $2k$ physical currents with no
equation insertions, suppose the supports in physical
units force every matching to contain a pair at
distance at least $\Delta>0$ on the torus. This holds
for two separated groups each with odd count.
With a bounded gauge multiplier of modulus at most one,
the absolute value of the signed reading is at most
$$
           A_N (C\beta a^{-3}/d)^k
                        \exp[-d\Delta/(2a)] .                        \tag{3}
$$
Here $d=g^{13/6}$ and $A_N$ is from
[signed (1)–(3)](wilson_subdivision_signed_dec23.md).
Each original spin row has norm at most
$C\sqrt\beta\,a^{-3/2}$ by its site factor and the number
of sites in the lift. Use the second line of signed (3)
at parameter one and least matching distance at least
$\Delta/a$. The same estimate holds with a finite sum
of mixed spin matrices with bounded coefficients.
At fixed $k$ the bound tends to zero faster than any
power of $a$ in this window. No such conclusion is
drawn across the full mass search from the local pole.
In particular (2) does not bound the PR75 determinant
at $N/3$ and supplies no admissible root.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
