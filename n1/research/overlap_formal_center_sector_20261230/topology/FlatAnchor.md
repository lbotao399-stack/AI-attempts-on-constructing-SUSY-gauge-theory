# Lifting the four flat zero modes on the seven exceptional cuts

Issue [1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), topology supplement. Human operator Renko6626, derivation and checks by OpenAI Codex, flat-holonomy subagent. This is a finite analytic proof submitted for review. The Lean and symbolic portions are identified below.

**Result.** For every even side $N\ge2$, every $\beta\ge0$ and each of the **36** parity-zero labels, the original one-Majorana massless integral $Z_{B,0}$ is strictly positive. We exhibit a field with
$$
 \max_p\|1-(-1)^{B_p}U_p\|\le 2^{-19}/N^2,\qquad
 \sigma_{\min}(D)\ge 2^{-50}/N.
$$
These bounds concern a reference field. In particular they do not bound the inverse on all fields. The new step is an explicit nonflat perturbation for the seven exceptional labels, including the coarsest even sides. The earlier smooth-anchor proof in [#907, independent_volume/anchors.md, lines 5–14 and §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/independent_volume/anchors.md) already gives large-$N$ anchors for all 64 labels, with further bounds. Its §1, lines 16–29, gives the informal flat classification used here.

## Inputs and conventions

All local path references below are relative to [main 2132234d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research). In `overlap_adjoint_20261205/` we use `overlap_spin_regulator_dec25.md` lines 19–64, 93 onward, `nonabelian_center_index.md` §§3–5, `spectral_mass.md` §2 and `quantitative_normalization.md` §§1–3. See also `overlap_d11_nonexact_center_flux_20261226/anchors.md` lines 6–52, 54–107. We use the four antiperiodic spin signs and periodic fundamental links throughout. The Haar probability product includes $W_\beta((-1)^{B_p}U_p)$ on all plaquettes at $\theta_{\rm top}=0$. The ordered variables are site, spin, color. The exponent is $+\lambda^T C D_m\lambda/2$ with $C=\mathrm{spinJ}^{-1}\Gamma$, $D_m=m+(1-m)D$ and $\mathrm{Pf}(C)=1$. The cited spectral and orientation results give the globally nonnegative massless Pfaffian.

Use [November donor 986dd35e](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF), `Lattice/Frame.lean` lines 26–46 (signed hops), `Lattice/Cliff.lean` lines 13–43 (spin matrices), `Operator/Gap.lean` lines 21–48 (Wilson polynomial), `Lattice/Overlap.lean` lines 14–28 and 52–63 (spectral sign and half overlap). Write $T_j$ for the forward shift with signed adjoint transport, $\gamma_j$ for the Hermitian Clifford matrices, $\Gamma$ for the grading and
$$
 X=-1+\sum_{j=1}^4\left(1-\frac{T_j+T_j^*}{2}
               +\gamma_j\frac{T_j-T_j^*}{2}\right),\quad H=\Gamma X,
 \quad D=\tfrac12(1+\Gamma\operatorname{sign} H).
$$
For real link variations, $H^2=X^*X$ and $2D-1=V=XR^{-1}$ with $R=(X^*X)^{1/2}$. The polar factor here is well-defined even when $D$ has a kernel.

## Flat inputs

Use the representative with $B_{ij}=b_{ij}$ on the double outgoing wrap, zero elsewhere. A09 permits any other representative of the same periods by a simultaneous central link change, preserving Haar and the corrected faces and pulling back charged spectators. In the bounds on the links themselves we work in the displayed representative. The six bits are in the order $12,13,14,23,24,34$.

`Flat.lean` proves the following finite statements. In $\mathbb F_2^2$, assign the four elements to $1,I,J,K$ with $I=-i\sigma_1$, $J=-i\sigma_2$, $K=IJ$. Put these matrices on the respective crossing links, with identity elsewhere. The commutator signs are given by the binary symplectic pairings. `Pauli.special_unitary`, `Pauli.face` and `Pauli.seam` verify determinant, unitarity, the oriented face and the signed adjoint action in Gaussian-integer matrix entries for these representatives. `even_iff_flat` characterizes realizability by these four Pauli choices per direction, with the pivot construction `chooseWrap`. `classify`, `noncut_AP`, `counts` give the exhaustive AP obstruction for this family.

For nonzero even labels, exactly seven have one periodic combined color. They are the cuts $b_{ij}=u_i+u_j$, $u$ nonconstant, equivalently $b_{jk}=b_{1j}+b_{1k}$ for $1<j<k$. The other 28 have at least one AP direction per color. At zero label, choose the identity field. Four equal noncentral Pauli wraps instead give two periodic combined colors at that same label (`same_zero_flux`). This distinguishes flux, holonomy and the spin boundary conditions.

Each flat spin-color mesh has singular square
$$
 s(p)^2=\tfrac12(1+b(p)/r(p)),\qquad
 b(p)=-1+\sum_j(1-\cos p_j),\qquad
 r(p)^2=b(p)^2+\sum_j \sin^2 p_j\ge1.
$$
In fact $r^2=1+2\sum_{j<l}(1-\cos p_j)(1-\cos p_l)$. A zero requires $p=0$ modulo $2\pi$. If $b<0$, write $z=\sum_j(1-\cos p_j)<1$. Then $r^2\le1+z^2$ and $r\le1+z$, so $r(r-b)\le2$. Hence $s^2\ge\sin^2(p_j)/4$, also true for $b\ge0$. At any nonzero momentum either some sine has magnitude at least $\sin(\pi/N)$ (even $N$), or $s=1$. The gap off all flat zeros is at least $\sin(\pi/N)/2\ge1/N$. This suffices for the 28 noncut labels and the chosen trivial representative.

## Two transverse link variations

For a nonzero cut split the axes into $S,T$, with $d=|T|=1$ or $2$ and $|S|\ge2$. Set the flat wraps to $I$ on $S$ and $J$ on $T$. Combined spin-color signs are AP precisely on $S$ for color $I$, on $T$ for color $J$ and nowhere for color $K$. Let $P$ denote the projector onto the four constant spin columns of color $K$ and $Q=1-P$. Fix distinct $\mu,\nu\in S$. With $k_j=(\pi/N)1_{j\in T}$ define
$$
 f_\mu(x)=\cos(k\cdot x),\qquad f_\nu(x)=\sin(k\cdot x),\qquad f_j=0\text{ otherwise}.
$$
On the fundamental cell **left multiply** each flat outgoing link by $\exp(-t f_j(x) I/2)$. These are ordinary fundamental link variables. The adjoint of this factor is $\exp(t f_j L)$ with $L K=J$, $LJ=-K$, $LI=0$. A corrected face differs from identity only for one varied direction and one direction in $T$. Conjugation by the $J$ wrap reverses $I$. This continues the sine or cosine with a minus sign across that seam, precisely its extension to $x_j=N$. Thus the corrected fundamental chord is bounded by $|t|\pi/(2N)$, using the one-step phase difference. All modified off-wrap links have chord at most $|t|/2$ from identity.

Expand at $t=0$, with subscripts denoting Taylor **coefficients**. Write $X_1=B'$ to distinguish it from the background cochain. On the $J,K$ subspace with zero momenta along $\mu,\nu$, the flat signed shifts in those axes are identity. The perturbation preserves this subspace since both functions are independent of these axes. The forward and reverse Taylor coefficients give
$$
 B'=L(\gamma_\mu f_\mu+\gamma_\nu f_\nu),\qquad
 (B')^*=-B',\qquad X_2=1/2
$$
there. The last equality uses $L^2=-1$ there and $f_\mu^2+f_\nu^2=1$. Consequently $B'_{PP}=0$. In $Q$, only the two normalized color-$J$ modes with momenta $e k$, $e=\pm1$, couple at first order to $P$. These are distinct for every even $N\ge2$. For these modes set
$$
 A_e=B'_{eP}=(\gamma_\mu-e i\gamma_\nu)/2,\quad B'_{Pe}=-A_e^*,\qquad
 G=\sum_j\gamma_j\sin k_j,\quad Y_e=b+e i G,\quad U_e=Y_e/r,
$$
where $b=b(k)$, $r=r(k)$. The unperturbed triples $(X_0,R_0,V_0)$ are $(-1,1,-1)$ on $P$ and $(Y_e,r,U_e)$ on these modes.

## Second-order Schur coefficient

On the full matrix $M=1+V=2D$ let $F=M_{PP}-M_{PQ}M_{QQ}^{-1}M_{QP}$. Only the complementary block is inverted. For real $t$, $M+M^*=M^*M$. Compress this identity by $x\mapsto(x,-M_{QQ}^{-1}M_{QP}x)$ to obtain $F+F^*=F^*F$. We have $F_0=F_1=0$ since $B'_{PP}=0$ and the constant off-diagonal blocks vanish. Thus $F_2$ is anti-Hermitian.

From $R^2=X^*X$ and $VR=X$ we obtain
$$
 (R_1)_{eP}=\frac{Y_e^*+1}{1+r}A_e,\quad
 (V_1)_{eP}=\frac{1-U_e}{1+r}A_e,\quad
 (V_1)_{Pe}=B'_{Pe}\frac{1-U_e}{1+r}.
$$
All other modes have vanishing first-order cross blocks. Since $(V_2)_{PP}=(X_2)_{PP}+(R_2)_{PP}-(V_1R_1)_{PP}$ and the first two terms are Hermitian, $F_2$ equals the anti-Hermitian part of
$$
 -\sum_e\frac{B'_{Pe}}{(1+r)^2}
 \left[2(1-U_e)(1+U_e)^{-1}+r(U_e^*-1)\right]A_e.
$$
Indeed the last Schur term adds $(1-U_e)^2(1+U_e)^{-1}$ to $(1-U_e)(1+rU_e^*)$ inside the brackets. Now $(1-U_e)(1+U_e)^{-1}=-e i G/(r+b)$ and $r+b>0$. Since $B'_{Pe}=-A_e^*$ the anti-Hermitian part can be taken inside. The two Clifford cross terms give $\sum_e B'_{Pe}(e i G)A_e=\gamma_\nu G\gamma_\mu$. For the Schur complement $F/2$ of the **half overlap**, the result is
$$
 (F/2)_2=\frac{1+2/(r+b)}{2(1+r)^2}\gamma_\nu G\gamma_\mu.
$$
All four singular values are the scalar prefactor times $a=\sqrt d\sin(\pi/N)$. Here $r\le\sqrt3$, $r-b\ge1/2$. For $d=1$ these follow from $r=1$, $b=-\cos(\pi/N)$. For $d=2$, $r-b=\sqrt{1+2z^2}+1-2z$ decreases on $0\le z=1-\cos(\pi/N)\le1$, with minimum $\sqrt3-1$. Since $a\le5/N$ and $(r+b)(r-b)=a^2$, the singular values are at least $(r-b)/(a(1+r)^2)\ge N/90$.

## Explicit remainder and gap for every even side

Take $\rho=1/(16N)$. Continue $H$ to complex $t$ with the inverse shift in place of the reverse adjoint. For $|t|\le\rho$, each of the four affected forward or backward terms changes by at most $\exp(|t|)-1$ because its spin coefficient has norm one and $\|L\|=1$. Consequently $\eta=\|H(t)-H(0)\|\le5|t|$. At $t=0$ we have $H(0)^2\ge1$. Write the sign difference as
$$
 \frac1\pi\int_{\mathbb R}
 (H(t)-iy)^{-1}(H(0)-H(t))(H(0)-iy)^{-1}\,dy.
$$
For real $t$ this follows from the scalar sign integral by the spectral theorem. For complex $t$ this defines its holomorphic continuation. The integrand norm before the factor $1/\pi$ is at most $\eta/((1-\eta)(1+y^2))$ by the Neumann series. Thus $\|D(t)-D(0)\|\le \eta/(2(1-\eta))\le4|t|$ throughout the disc. All estimates have slack for continuation across its boundary.

The $Q$ block at zero has minimum singular value at least $1/N$. Its inverse at $t$ has norm at most $2N$, and the two off-diagonal blocks of $D(t)$ have norms at most $4\rho$. Therefore $F(t)/2$ is holomorphic with norm at most $4\rho+32N\rho^2=6\rho$. Put $\delta=2^{-16}$ and $t_*=\delta\rho=2^{-20}/N$. Cauchy's coefficient bounds give
$$
 \|F(t_*)/2-t_*^2(F/2)_2\|\le 6\rho\delta^3/(1-\delta)
 \le \rho\delta^2/2880.
$$
The leading minimum singular value is at least $Nt_*^2/90=\rho\delta^2/1440$. Hence $\sigma_{\min}(F(t_*)/2)\ge Nt_*^2/180$. Factoring $D(t_*)$ into the two block unitriangular factors and the diagonal blocks $F(t_*)/2$, $D(t_*)_{QQ}$ costs at most $1+8N\rho\le2$ per inverse triangular factor. Thus
$$
 \sigma_{\min}(D(t_*))\ge 2^{-40}/(720N)\ge 2^{-50}/N.
$$
The face estimate above now implies the asserted corrected chord bound.

## A gauge-integrated corollary

Write $n=N^4$, $g=2^{-50}/N$, $\Delta=g/64$. In the product of fundamental balls of radius $\Delta$ about the reference, each corrected face chord is at most $2^{-19}/N^2+4\Delta<1/960$. The reference and every field in this ball satisfy the cited Hermitian Wilson gap $1/\sqrt2$. Since adjoint transport changes by at most $2\Delta$, all eight terms give $\|\Delta H\|\le16\Delta$. The same resolvent difference, now with two real endpoints, gives $\|\Delta D\|\le8\sqrt2\Delta<g/2$. Thus every singular value is at least $g/2$ throughout this ball. The orientation and square identity imply $\operatorname{Pf}(CD)\ge(g/2)^{6n}$. Already this proves positivity.

A stronger bound avoids assigning the worst gap to all $12n$ slots. The ball differs from the associated flat field by at most $4t_*+8\sqrt2\Delta<1/(2N)$ in overlap norm. Consequently the ordered singular values outside the first four slots are at least half their flat values. At a flat field each mesh point gives four spin slots with the same $s$, contributing $s^2$ to the square root of the product. Each color with an AP axis contributes at least $2^{-4n}$ by the sine product in #907 `anchors.md` lines 68–80, choosing the axis separately for each color.

For a fully periodic color omit $p=0$ and group the momenta according to the **first** nonzero sine. The remaining corners have $s=1$. For each string along the chosen axis, the product lower bound on the $N-2$ relevant points is
$$
 \prod_{\ell\ne0,N/2}\frac{\sin^2(2\pi\ell/N)}4
 =N^4\,2^{4-4N}\ge2^{-4(N-2)}.
$$
Here $0\le\ell<N$. The identity follows by evaluating the quotient $(z^{N/2}-1)/(z-1)$ at $z=1$ and using that each nontrivial root occurs twice among the doubled phases. It includes the empty product at $N=2$. The string counts are $2^j N^{3-j}$ for $0\le j<4$, so the lower bound for this color is $2^{-4(n-16)}\ge2^{-4n}$. For our references there is at most one such color. All flat singular values are at most one, so omitting four slots even when the flat field is invertible only increases the product. Applying the factor $1/2$ to the other $12n-4$ slots and $g/2$ to the first four yields $\operatorname{Pf}(CD)\ge g^2 2^{-18n}$.

Haar translation and `quantitative_normalization.md` lines 62–132 now give the explicit all-even-label estimate
$$
 Z_{B,0}\ \ge
 (\Delta^3/24)^{4n}\,g^2\,2^{-18n}
 \left(\frac{\exp[\beta(1-1/(2\cdot960^2))-8/3]}{24\cdot960^3}\right)^{6n}>0 .
$$
This estimate retains the convolution and all group variables. Its Haar-ball cost grows like $n\log N$ in the negative logarithm, so it gives no finite physical-volume weight comparison. By the cited A09 input and four-sign transfer, the other **28** labels force at least two zero slots on support and $Z_{B,0}=0$. This supplies an actual integrated counterexample to equality across arbitrary external labels, for instance zero periods versus $b_{12}=b_{34}=1$ alone. The positivity of the odd first mass coefficient on sufficiently fine lattices is the earlier #907 input. We make no assertion of that positivity at every even side. The odd-vacuum zero never serves as a denominator. Keep all source polynomials undivided at every accidental or forced zero and retain all saturated insertions with their ordered signs. The argument changes no physical vacuum, continuum limit, or milestone.

## Reproduction boundary

From this directory, `lean Flat.lean` checks the finite wrap classification and prints the axiom audit. Lean 4.19.0 and Lean 4.32.0 gave matching output. The nonflat perturbation proof and the Haar bound above are mathematical derivations outside Lean. With SymPy 1.14.0 run `python3 -I -B perturb.py`. It checks all seven exceptional cuts at $N=2$ by applying both orientations of the signed Wilson polynomial on the pertinent four-spin columns over all 192 coordinates, including the two first-order Fourier modes. Separately it computes the second-order Schur coefficient from the square-root recurrence, keeping the Hermitian terms, in exact polynomial arithmetic modulo $r^2=b^2+d\sin^2(\pi/N)$ for $d=1,2$. The first run compared unexpanded matrix entries structurally. The corrected check expands the differences before testing zero. These calculations verify the displayed finite identities, with no numerical integral or uniform estimate inferred from a fixture.
