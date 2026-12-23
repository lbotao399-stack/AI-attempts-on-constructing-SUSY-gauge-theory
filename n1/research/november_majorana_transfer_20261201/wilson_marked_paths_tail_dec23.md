# A joint Wilson frequency tail before taking the thermal logarithm

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, B08.5 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the original cube](wilson_marked_paths_target_dec23.md)
at **2ed9a6bd62fdbabb01d48fba5219b1dadf5939ad**.
Here the arithmetic restriction $3\mid N$ is unnecessary.
All powers of a density are on its support. We use the
Schatten norms with unnormalized trace.

## 1. Counting paths with high angular frequency

Use the [enlarged transfer (1),(5)](wilson_thermal_lift_dec20.md),
blob **0dd9605ab9c1788c4d4d0d6ed35510a37d6f1eb8**, and
[the circles and positive tests (2)–(6)](wilson_thermal_path_dec20.md).
Write $G=W K^{1/2}P_{\rm G}$ on the kinetic input with gauge
projection $P_{\rm G}$ and spatial convolution $K$. Here $W$
is the spatial lift including the auxiliary links $Y$ and
$W^\dagger W=B$, the magnetic weight times the coherent density.
Put $T=G^\dagger G$ and $\rho_s=(GG^\dagger)^N/Z_1$ on the
enlarged output. In particular $\operatorname{Tr}\rho_s=1$.

Take any $d$ parallel straight segments $P_i$ on one spatial
slice, with the same direction and length $1\le L\le N$ and
pairwise disjoint bonds. For a fundamental anti-Hermitian
traceless direction $X_i$ of norm one, $D_{X_i}$ generates
the prefix circle on this segment, with pullback
$\exp(\mathrm i tD_{X_i})$. It fixes $Y$ and Fock space,
and left translates the full path product by $\exp(Lt X_i)$.
Let
$$
   E_i=\mathbf1_{\{|D_{X_i}|\ge L/2\}},\qquad
   n=\sum_{i\ {\rm segments}} E_i .
$$
The projections commute. For absolute positive $c,\gamma$
and uniform $C$, whenever $L\ge C\beta$,
$$
 \boxed{\displaystyle
   \operatorname{Tr}\rho_s\exp(\gamma L n/\beta)
        \le\exp\!\left(C N^2\beta^{-1/32}+d e^{-cL/\beta}\right).}       \tag{1}
$$
This tests one slice, including winding segments. Its surface
cost is paid once for the whole list. There is no assertion
of independence of its spectral measurements.

Use the positive input $\widehat T$ of path (3) for precisely
this list. Its direction average chooses independent uniform
directions for the $d$ circles. Set $h=\lfloor N/2\rfloor$,
$b=N-2h$ and $H=T^{1/2}\widehat T T^{1/2}$. Path (4) gives
$$
  \widehat T\ \ge\
  G^\dagger\,\mathbb E_X
   \prod_{i\ {\rm segments}}
       (1+z e^{-A\beta u^2 L-2u D_{X_i}})\, G ,
   \qquad 0<u\le1,\quad z>0 ,
$$
with its fixed $A$. Path §4 gives
$$
               \operatorname{Tr} T^b H^h
                      \le Z_4(1+z)^{hd}.                            \tag{2}
$$
Indeed that argument uses disjoint bonds, an unmarked neighbor
on either side of every marked time, and a perpendicular spatial
transfer axis. Each selected segment and its two kinetic strips
remain on one slice for that axis. Neither maximal packing nor
translation symmetry of the list is used. The scalar ratios on
both strips times the damping have modulus at most one, also
after the direction average. All color holonomies are integrated
with the original sign. The spin comparison used there gives
$\log(Z_4/Z_1)\le C N^3\beta^{-1/32}$.

Instead of bounding a sum of expected logarithms, retain one
whole product. For positive eigenvalues $\lambda_j$ of $T$
with orthonormal eigenvectors $\psi_j$, put
$w_j=\lambda_j^N/Z_1$ and $q_j=(\psi_j,\widehat T\psi_j)/\lambda_j$.
Two scalar convexity steps give
$$
 \begin{aligned}
  \frac1{Z_1}\operatorname{Tr}T^b H^h
   &\ge \frac1{Z_1}
     \sum_{j\ {\rm states}}\lambda_j^b(\psi_j,H\psi_j)^h\\
   &=\sum_{j\ {\rm states}} w_j q_j^h
     \ \ge\
     \left(\frac1{Z_1}\operatorname{Tr}T^{N-1}\widehat T\right)^h .
 \end{aligned}                                                       \tag{3}
$$
The exponent is $b+2h=N$, also for odd $N$. The analytic
maps in path §3 give these positive forms on the inputs.
One can sum over finitely many states first, accounting for
the omitted weight at zero in the second Jensen inequality.
Cycling $G$ gives $G T^{N-1}G^\dagger/Z_1=\rho_s$. Thus
$$
 \operatorname{Tr}\rho_s\,\mathbb E_X
     \prod_{i\ {\rm segments}}(1+z e^{-A\beta u^2L-2uD_{X_i}})
     \ \le\ (Z_4/Z_1)^{1/h}(1+z)^d .                                \tag{4}
$$
The trace with an unbounded positive test means the sum
of its forms with these state weights, or equivalently the
limit of spectral truncations.

The starting vertices are distinct, since the first bonds
are distinct and oriented alike. Gauge rotations at them
independently conjugate the corresponding $X_i$ and preserve
$\rho_s$. A rotation at an interior or last vertex of a
different segment cancels there in the prefix change.
Hence the traced joint spectral law is the same for any
prescribed directions. In particular independently replacing
$X_i$ by $-X_i$ and averaging in (4) replaces every exponential
in $-2uD_{X_i}$ by its hyperbolic cosine. This argument is
inside the trace, with no joint spectral assertion for
different directions on the same path.

Take $u=\kappa/\beta$ with $0<\kappa\le\min(1,1/(4A))$
and $z=e^{-\kappa L/(4\beta)}$. Every new factor is at least
one, and on $E_i$ it is at least
$\tfrac12\exp(\kappa L/(2\beta))$. For
$L/\beta\ge4\log(2)/\kappa$ this is at least
$\exp(\kappa L/(4\beta))$. This proves (1).

## 2. One half step on each side

Write $B_0=C N^2\beta^{-1/32}+d e^{-cL/\beta}$ for the
exponent in (1), and set
$$
  k=\frac{\beta}{\gamma L}\big(B_0+2N\log N\big),\qquad
  P=\mathbf1_{\{n\le k\}}.
$$
Use real $k$ even if $k>d$. Markov and (1) give
$\operatorname{Tr}\rho_s(1-P)\le N^{-2N}$.
For any projection $Q$ in the enlarged space,
$$
 \|Q\rho_s^{1/(2N)}\|_{2N}
   =\|\rho_s^{1/(2N)}Q\|_{2N}
   \le (\operatorname{Tr}\rho_s Q)^{1/(2N)}.                         \tag{5}
$$
Diagonalize $Q\rho_s^{1/N}Q$ on its range and apply scalar
Jensen with power $N$ in each vector. Consequently
$\|(1-P)\rho_s^{1/(2N)}\|_{2N}\le1/N$.

For each segment choose any bounded operator $H_i$ satisfying
$\|H_i\|\le1$ and $(1-E_i)H_i(1-E_i)=0$. Dependence on
other segments is unrestricted. Put
$M=d^{-1}\sum_{i\ {\rm segments}} H_i$. For unit vectors
$f,g$ in the range of $P$,
$$
 \begin{aligned}
 |(f,Mg)|&\le\frac1d
     \sum_{i\ {\rm segments}}(\|E_i f\|+\|E_i g\|)
                \le2\sqrt{k/d}.
 \end{aligned}
$$
Indeed use $H_i=E_iH_i+(1-E_i)H_i E_i$ and
$(f,n f),(g,n g)\le k$. Split $M=PMP+(1-P)M+PM(1-P)$.
By (5) and Schatten Hölder,
$$
 \boxed{\displaystyle
 \|\rho_s^{1/(2N)}M\rho_s^{1/(2N)}\|_N
       \le 2\sqrt{k/d}+2/N .}                                      \tag{6}
$$
The trivial bound is one. The same right side times $C_1 C_2$
bounds $|\langle\Phi_1,M\Phi_2\rangle_2|$ with
$\Phi_i=\rho_s^{1/(2N)}A_i$ and
$\|A_i\|_{2N/(N-1)}\le C_i$. The pairing is the trace
of the first adjoint times the second, with arbitrary common
spectator space. This follows directly by Hölder since
$1/N+2(N-1)/(2N)=1$.

## 3. Why the joint test matters

For one projector of probability $N^{-1}$ the last factor
of (5) alone is $N^{-1/(2N)}$. More sharply, let the density
on two states be $\operatorname{diag}(1-1/N,1/N)$ and take
the column supported just on the second unit vector. Its
inverse half-step norm is $N^{1/(2N)}$ but its conditional
probability there is one. Using the same projection at $d$
labels makes the mean projection have conditional value one
too. This example violates (1) for $dL$ of order $N^3$
and $L/\beta\to\infty$. The joint exponential test is what
permits both the conditioning and the time exponent in (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
