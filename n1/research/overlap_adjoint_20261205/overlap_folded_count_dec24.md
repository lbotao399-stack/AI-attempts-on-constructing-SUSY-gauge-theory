# A four-dimensional spectral count on reflected time intervals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1, C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input main **7ef0ee900968475625861842939283c2f11bac5a**.
Output [adjoint overlap](./). Map 1.11.0, ledger
**5a50479e5a97341fbc6fd2fd20b554196b3eae2d** and assessment
**d67d3b566d1d7943d558abfc2741ea84d8853b8b**. All local inputs
use this main.

The [remaining positive test (5)–(6)](overlap_thermal_probe_positive_dec24.md)
concerns coincident descending rows at the physical sea mass.
The [physical count](overlap_thermal_density_spectrum_dec24.md)
controls a cubic torus. To use it at a time cut one needs an
estimate on a reflected interval sampled from that torus.
The older [reflected estimate (2)](overlap_sewing_bands_dec20.md)
has error per site of order $(\log\beta)^2/\beta^2$.

## 1. The law and the two masses

Use the original smooth [gauge product](gauge_weight.md) on the
periodic torus with $N=32\cdot3^i$ sites per axis, spatial
volume $A=N^3$, volume $V=N^4$ and $\beta=4/g^2$ with
$\beta/\log N$ in a fixed compact positive interval.
Space spin is periodic, time spin antiperiodic. For chirality
$\Gamma$ and Hermitian adjoint Wilson matrix $H$ keep the
[November half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**. With $C$
the charge matrix inside the Pfaffian, the positive-exponent
orientation gives
$$
 D=(1+\Gamma\operatorname{sign}H)/2,\qquad D_m=m+(1-m)D,\qquad
 p_m=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\qquad
 d\mathbb P_m=p_m\,d\mu_\beta/Z_m,\quad Z_m=\int p_m\,d\mu_\beta .
$$
Take $0\le m\le1$. Write $I$ for any **fixed** interval of
$2\le k\le N$ consecutive time slices. On its double $II$
repeat the spatial links in reverse slice order and the temporal
links in reverse order with inversion. Use identity crossings
and the spin seam at one crossing as in
[the two halves (1)](overlap_cut_observation_dec19.md).
Use a separate test mass $0\le z\le1$ on this double.
All its interior face chords are inherited and its crossing
faces are identities. The [switch bound and six pairs, lines 128–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L215),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**, thus give
$H_{II}^2\ge1/2$ by the same collar as on the torus.
The upper bound $49$ uses the four norm-one projected hop
pairs and the diagonal $3$ as in [the stencil (2)–(3)](plaquette_low_mode_count.md).

Write $\ell=1+\log\beta$. With the fixed log power $K$ of
[pressure (1)](overlap_thermal_density_pressure_dec24.md), set
$$
 s_*=\ell^K\beta^{-9/5},\qquad
 \epsilon=(s_*/\beta)^{1/4},\qquad
 \rho=\ell^5\epsilon,\qquad \alpha=\sqrt{\ell/\beta}.
$$
For every $v\ge0$ and all sufficiently large $N$,
$$
 \boxed{\displaystyle
 \mathbb E_m\,\#\{\sigma(D_{II,z})\le v\}
          \le C A k\left(v^4+\rho^4\right),\qquad
                  \rho^4=\ell^{20+K}\beta^{-14/5}.}                 \tag{1}
$$
Here and below $C$ in inequalities is a constant. Singular
slots have complex multiplicity. The same bound holds for the
Hermitian dilation $\mathcal B$ in [reflected bands §2](overlap_sewing_bands_dec20.md)
by the two copies of the singular list of $b_{I,z}$ in
$2\Gamma_{\rm full}D_{II,z}$. Indeed on the double,
$|D_{II,z}|^2=z^2+(1-z^2)|D_{II,0}|^2\ge |D_{II,0}|^2$
by polarity and $\|D_{II,0}\|\le1$. It suffices to count at zero.
In particular (1) uses the original vacuum denominator even
for $z\ne m$. There is no restriction on $k$ relative to $\beta$.

## 2. Folding the color rows before estimating the sign

Take the largest dyadic integer $R\le1/\epsilon$. On the
event in [the physical estimate §§1–2](overlap_thermal_density_spectrum_dec24.md),
blob **65d8a5a1d3a106308a71ba2045689ba58f44d43c**, the
[color rows (1)–(3)](overlap_path_rows_dec20.md), blob
**ce2da2dbd6f781b1b1d980ae0a8c01a55903b91a**, supply one
periodic matrix $F$ with $FF^\dagger=1$ at each site, acting
identically on spin. For an oriented straight segment $x,y$
of length $h\le R$, with adjoint transport $O(x,y)$ from $y$
back to $x$, they give a splitting
$$
 O(x,y)F(y)-F(x)=M(x)+L(x),\qquad
 \|M(x)\|_{\rm HS}\le C\ell\alpha\sqrt h,\qquad
 \left(V^{-1}\sum_{x\ {\rm sites}}\|L(x)\|_{\rm HS}^4\right)^{1/4}
       \le C\ell^2 h\epsilon .
$$
Off this event take just a constant orthonormal row and put the
entire error into $L$. Its norm is bounded and the event costs
at most $\exp(-Vs_*)$ in probability by the case of zero
deletions. Translate the original construction by an independent
uniform torus site and then translate it back, including the
starting points of segments. The law is invariant because the
temporal spin transition conjugates the translated stencil.
Thus for each prescribed start, direction and length the fourth
mean bound holds over the joint sampling. This choice of a single
translation for all segments never changes a physical eigenvalue.

Lift $I$ to $0,\ldots,k-1$. On the doubled time circle read
the ordered list of original slices
$$
      0,1,\ldots,k-1,k-1,k-2,\ldots,1,0
$$
periodically, and put the row of the indicated site on each
copy. For any fixed spatial segment the old estimate applies
at that slice. For a temporal segment delete the stationary
steps and cancel consecutive opposite steps. The remaining
walk on the lifted interval is monotone. Its ordered color
product is unchanged since the deleted factors were identities
or adjacent inverses. The final length $h'$ is at most $h$,
even for multiple wraps of the double. For $h'=0$ the error is
zero. Otherwise apply the estimate at this particular start
and length $h'$. The spin transition multiplies both sides and
has norm one. This step compares colors before inserting spin
in the free and physical shifts. In particular a spin winding
of the double need not be a winding of the original torus.

For an array on the double use $|\,\cdot\,|_p$ for the
$p$-th mean of its block Hilbert–Schmidt norm over the $2Ak$
sites **and** this joint sampling. For $p=\infty$ use the
essential supremum. We have obtained
$$
 |M|_\infty\le C\ell\alpha\sqrt h,\qquad
 |L|_4\le C\ell^2 h\epsilon                                        \tag{2}
$$
on the double, for every straight segment prescription of fixed
length $h\le R$. A deterministic clipping at the first threshold
is allowed. It gives a bounded remainder. The error estimate is
an averaged fourth power, with no need for a simultaneous good
event on every short interval.

## 3. Weighted comparison on the rectangular torus

Use the copy extension of [the Hermitian comparison (1)–(7)](overlap_path_lift_dec20.md),
blob **cf0d2738ff5584a48f4a20b7095d2351c0fc3cd8**.
For clarity, on a segment put $P_x=F(x)^\dagger F(x)$ and
$$
 K_I=F(x)^\dagger O(x,y)F(y)+(1-P_x)(1-P_y),\qquad W_I=K_I-1 .
$$
Here the subscript on $K_I,W_I$ denotes the segment only.
Use these contractions for the color hops of $\widetilde H$,
including the original spin signs in the shifts. With a real
smooth compactly supported $f$ equal to the sign on
$1/\sqrt2\le |x|\le7$, write
$$
 \widetilde A=(\Gamma+f(\widetilde H))/2,\quad
 A_{\rm f}=\Gamma D_{\rm f},\quad
 \widetilde A F^\dagger=F^\dagger\Gamma D_{II,0}.
$$
The free operator acts on the copies on this same double.
For $\rho\le t\le1$ take $\Lambda=|A_{\rm f}|+t$.
We verify the version of that comparison needed here,
$$
 \boxed{\begin{aligned}
 \Lambda^{-1/2}(\widetilde A-A_{\rm f})\Lambda^{-1/2}&=G+L,\\
 \|G\|&\le C\ell^2\alpha/\sqrt t,\qquad
 \mathbb E\|L\|_4^4\le C(2Ak)\rho^4 .
 \end{aligned}}                                                     \tag{3}
$$
The norm with subscript four on an operator is the Schatten
norm on the whole copy space. Both parts are Hermitian.

First, with $p$ the centered four-momentum, the free singular
value is scalar and at least $c|p|$ by [the free symbol](free_anchor.md).
Time frequencies are odd multiples of $\pi/(2k)$.
A nonempty band through $v$ requires $kv\ge c'$ and hence
$Nv\ge c'$. Its number of momenta is at most
$C(1+Nv)^3(1+kv)\le C'Ak v^4$. Dyadic summation gives a
site diagonal of $\Lambda^{-4}$ bounded by $C\ell$ times
identity for $t\ge\rho$. Consequently a multiplication $Y$
and a free shift $S$ satisfy
$$
 \mathbb E\|\Lambda^{-1/2}YS\Lambda^{-1/2}\|_4^4
                  \le C(2Ak)\ell |Y|_4^4 .
$$
Use the polar factorization and trace Cauchy–Schwarz in
the comparison (7) field by field, then integrate. There
is no trace of the identity over unused copies.

For each direction the forward bond array $Y=W_e$ has
sliding means $Y_h$ at every dyadic length $h\le R$.
Equation (2) and the segment addition defect of comparison (2)
give
$$
 Y_h=G_h+L_h,\qquad |G_h|_\infty\le C\ell\alpha/\sqrt h,\quad
 |L_h|_4\le C\ell^3\epsilon,\qquad |Y|_8^2\le C\ell^2\epsilon .
$$
Indeed the defect of joining two segments is bounded by five
times the product of their row errors. The two clipped parts
at parent length $j$ cost $C\ell^2\alpha^2 j$.
The remaining terms cost $C\ell^2 j\epsilon$ in fourth mean,
using the absolute bound on one factor. Divide by $h$ and
sum the binary levels, using $\ell^2\alpha\sqrt R\to0$.
For the eighth mean at one bond use boundedness of the
remainder and $\alpha^2\le\epsilon$. These arguments use
translations of site means on the double only.

Telescope $Y_h-Y_{2h}=(Y_h-S^hY_h S^{-h})/2$.
For the bounded terms use
$\|(1-S^{\pm h})\Lambda^{-1/2}\|\le C\sqrt h$ by the free
symbol, and use $Rt\ge1$ at the last scale. The fourth
mean terms cost at most $C(2Ak)^{1/4}\ell^{4+1/4}\epsilon$
in the fourth mean of the Schatten norm by the preceding
multiplication estimate. These are the two bounds in (3)
for $\widetilde H-H_{\rm f}$.

For the smooth sign extension use the two ordered integrals
in comparison §4. The linear term has free unitaries on both
sides commuting with the weights. In the double insertion
the intermediate unitary at time $w$ has a block majorant
at distance $j$ bounded by
$\min(1,\sum_{r\ge j,\ {\rm exponential\ series}}(7|w|)^r/r!)$.
Its sum over centered displacements is at most $C(1+|w|)^4$
on every such rectangle by the four-dimensional ball bound.
At a fixed displacement, Hölder in the joint site and
probability mean bounds the product of the two bond arrays
by $|Y|_8^2$ with the maximum over the eight directions.
Apply the same multiplication estimate, sum displacements
and integrate against the rapidly decreasing Fourier transform
of $f$. This proves (3) by taking Hermitian parts.

## 4. Counting without the multiplicity of the copies

Take $t=\max(v,\rho)\le1$. Work in the lifted physical
subspace of absolute eigenvalues through $t$, by the
intertwining in §3. Impose the linear condition
$\mathbf1_{\{|L|>1/8\}}\Lambda^{1/2}u=0$. This deletes at
most $8^4\|L\|_4^4$ dimensions. For every surviving unit
vector $u$ the sign of the invertible free Hermitian operator
commutes with $\Lambda$. Hence for large $\beta$,
$$
 \begin{aligned}
 \langle u,|A_{\rm f}|u\rangle
 &\le |\langle\operatorname{sign}(A_{\rm f})u,\widetilde A u\rangle|
           +(\|G\|+1/8)\langle u,\Lambda u\rangle\\
 &\le t+\tfrac14(\langle u,|A_{\rm f}|u\rangle+t),\\
 \langle u,|A_{\rm f}|u\rangle&\le 5t/3,\qquad
      \|\mathbf1_{\{|A_{\rm f}|\le4t\}}u\|^2\ge7/12 .
 \end{aligned}
$$
Sum on an orthonormal basis of this surviving space. Its
projection is bounded by $F^\dagger F$, so the sum of the
last squared norms is at most
$\operatorname{Tr}(F\mathbf1_{\{|A_{\rm f}|\le4t\}}F^\dagger)
\le CAk t^4$ by the scalar site diagonal and the exact row
identity. Add back the deleted dimensions and apply (3).
For $v>1$ use the dimension $24Ak$. This proves (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
