# The signed magnetic contact at the fixed negative Ward endpoint

Issue 149, original Wilson–Majorana thermal refinement, $g^2=K/\log N$, $\beta=4/g^2$, fixed $K>0$. Take $m=-1/2592$. Let $G_{\sigma,BB}(0,\boldsymbol p)$ be the original two magnetic clover rows at equal time, Fourier transformed over their spatial displacement, with temporal-spin label $\sigma=\pm1$ and the complete joint coincident coherent insertion. The spatial input plane wave has norm one. For every finite real $r\ge1$,
$$
 \sup_{N,\boldsymbol p}g^{-2}|G_{\sigma,BB}(0,\boldsymbol p)|<\infty,
 \qquad
 \frac{1}{N^3}\sum_{\boldsymbol p\;\mathrm{spatial\ momenta}}
 \left|\sigma g^{-2}G_{\sigma,BB}(0,\boldsymbol p)
                -G^{\rm free}_{BB}(0,\boldsymbol p)\right|^r\longrightarrow0,
 \qquad \inf_{\boldsymbol p}G^{\rm free}_{BB}(0,\boldsymbol p)\ge\frac9{448}.
 \tag{1}
$$
The supremum uses the physical periods on which the refinement is defined. Every fixed spatial-displacement coefficient converges to its massive free Wilson–Maxwell value. The frequency statement permits exceptional sets of $o(N^3)$ momenta. The prescribed Ward separation is $N/3$ in time.

## Tilted fixed-mass pressure and the positive spatial marginal

Use the [fixed-negative Fock-frame estimate (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md). Give any spatial plaquette plane a stiffness in $[\beta/2,2\beta]$. For a real bounded simultaneous-color-invariant test $f$ of finitely many rooted spatial variables $\sqrt\beta\,v_P$, let $F$ be its sum over spacetime translations and use its original scale in every comparison. Denote the signed and pure partitions with this source $e^{tF}$ by $Z_m(t),Z_{\rm g}(t)$. The fixed-mass proof gives, with $V=N^4$ and $F(I,m)$ the flat canonical Fock density,
$$
 \left|\frac1V\log\frac{Z_m(t)}{Z_{\rm g}(t)}
        -\frac1{N^3}\log\|F(I,m)\|\right|
       \le C_{t,f,m}(\beta^{-1/15}+N^{-1}).                         \tag{2}
$$
Indeed the slice gauge multiplier commutes with the root-frame unitaries and the flat singlet trial projection. In the lower bound the surviving positive pure integral has exactly its prescribed spatial stiffnesses and tilt, with the temporal stiffness changed from $\beta$ to $(1-\beta^{-1/15})\beta$. The unpenalized integral increases under this change in its pointwise coordinate weight. Under this changed positive law, lower all stiffnesses by half and keep $F$ fixed. Jensen bounds the mean of the total scaled Wilson defect by the log ratio of the two tilted partitions. The two bounded tilts cost at most $2|t|\|f\|_\infty V$ and the [pure Gaussian determinant comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md) costs $CV$. Spatial and temporal translations consequently bound the mean defect at each individual face by $C_{t,f}/\beta$. The root-chord penalty for boxes of side between $l$ and $2l$ costs $C_{t,f}l/\sqrt\beta$ per site by the original path fillings and Jensen. The spin-shift loss and boundary deletion are unchanged. For the upper bound the same half-stiffness estimate holds with the positive norm tilt $\prod_{\rm slices}\|F(U,m)\|$, since this product lies between $e^{-C_mV}$ and $e^{C_mV}$. Relative entropy against the pure law with the *same* $e^{tF}$ then bounds the extra pressure by the expected slice log norm per spatial site. Comparison with the flat boxes costs $C_{t,f,m}(l^{-1}+l/\sqrt\beta)$ there. Taking $l=\lfloor\beta^{1/15}\rfloor$ proves (2).

The convex signed pressure has derivative at $t=0$ equal to the expectation of one copy of $f$ after division by $V$. This follows from the positive slice transfer and Schatten interpolation. Subtract (2) at $t=0$ from (2) at fixed $t$. The [pure Gaussian upper secant](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md) is $t\mathbb E_{\rm Maxwell}f+C_f t^2+o_N(1)$ for each bounded Lipschitz test. Both signs and then $t\downarrow0$ identify the full positive spatial marginal at fixed rooted fine offsets with the three-color Gaussian limit of covariance $\Pi$, the projection on exact four-dimensional plaquette arrays. A noninvariant test can be averaged in the common root color. Vary instead one spatial plane stiffness to $(1+s)\beta$. The pure log pressure increment is $-3s/4+O(s^2)+o_N(1)$ by the same Gaussian determinant comparison. The two signed convex secants give
$$
    \beta\langle1-q_P\rangle_m\longrightarrow3/4
                       \quad(P\ \mathrm{spatial}),                  \tag{3}
$$
where $q_P$ is the real quaternion component. In the positive slice law, $q_P\to1$ in probability by (3). On $q_P>0$, $\beta(1-q_P)=|\sqrt\beta v_P|^2/(1+q_P)$, hence its law converges to $|G|^2/2$ with $G$ of covariance $I_3/2$. Its mean tends to the mean of this limit by (3). This proves uniform integrability, also for a fixed sum of these defects. In particular each divided four-leaf magnetic clover has a uniformly integrable squared norm. The [equal-time coherent hierarchy](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_slice_gluino_hierarchy.md) at fixed negative mass now gives the claimed local limit. First clip both divided clovers. Use the hierarchy against the bounded clipped gauge spectator. Remove the clips by (3), the uniformly bounded coherent two-row operator and Cauchy–Schwarz. The argument applies to any fixed pair of spatial planes and offsets, with any fixed equal-time gluino word in place of the two rows.

## Control of all spatial modes in mean

Disintegrate the positive physical slice trace over its spatial gauge field. It gives a conditional Fock density, for instance by taking Radon–Nikodym derivatives of the finitely many bounded Fock matrix units against the positive slice marginal. Write $C$ for its one-particle correlation matrix in the doubled canonical row space with norm fixed by the canonical anticommutators, so $(u,Cu)=\langle c(u)^*c(u)\rangle_U$. It obeys $0\le C\le I$ and its conjugate under the row-adjoint antiunitary is $I-C$. Write $S$ for conjugation by the spatial Fock density on the same row space. Its Hermitian logarithm reverses sign under this antiunitary, and $S,S^{-1}$ are uniformly bounded. In this paragraph expectation refers to the actual positive spatial marginal. The [fixed-mass excitation bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md) and identity (3) of the equal-time hierarchy give
$$
 N^{-3}\mathbb E\operatorname{Tr}[(\log S)_+ C]\longrightarrow0 .     \tag{4}
$$
Choose $\epsilon>0$ below half the gap in $|\log S(I,m)|$ on the infinite flat spatial torus of momenta. The gap is positive since $1+m+\sum_{i\ \mathrm{spatial\ axes}}(1-\cos k_i)>0$ and zero energy requires all spatial sines to vanish and this quantity to be one. The expected fraction of eigenvalues of $\log S$ in $[-\epsilon,\epsilon]$ tends to zero. Bound its indicator above by a continuous function supported inside the free gap. Uniform spectral approximation and finite-range approximation to the inverse occupation matrix reduce its normalized trace to finitely many normalized traces of closed spatial words. Their mean flat limits follow by (3) on a fixed root tree. This gives zero for the flat limiting trace.

Let $P_+,P_-,P_0$ select eigenvalues above $\epsilon$, below $-\epsilon$, and in the remaining interval respectively. Then $\mathbb E\operatorname{Tr}(P_+ C+P_-(I-C)+P_0)=o(N^3)$ by (4) and row adjunction. For the Hilbert–Schmidt norm use
$$
 \|C-P_-\|_{\rm HS}^2
 =\operatorname{Tr}(C^2-2CP_-+P_-)
 \le\operatorname{Tr}[P_+C+P_0+P_-(I-C)].
$$
Cauchy–Schwarz over at most $12N^3$ rows gives $N^{-3}\mathbb E\|C-P_-\|_1\to0$. A continuous function of $\log S$ equal to one below $-\epsilon$ and zero above $\epsilon$ replaces $P_-$ at the same cost. It has uniformly bounded finite-range gauge-polynomial approximations in operator norm, as do the two factors $S^{\pm1/2}$ in the complete coherent source map. These approximations follow by polynomial approximation on their fixed compact spectral intervals and of the inverse of the finite-range occupation matrix.

In the exact two-row map first reorder the two Grassmann factors, retaining their sign. Its canonical expression uses one factor $S^{-1/2}$ on each annihilation row to the left of the central Fock density and $S^{1/2}$ on each creation row to its right. This follows by splitting $F^{-1/2}(c\cdots F\cdots c^*)F^{-1/2}$ between the ordered rows. Any resulting ordered pair expectation is a matrix element of $C$ after row adjunction, or of $I-C$ by the anticommutation relation. There are finitely many such pairings of the original two spin columns, with fixed changes of row basis and coefficients. Thus sandwiching the trace-norm error above by the bounded coherent row matrices and bounded clover multipliers gives an expected trace-norm error $o(N^3)$ at any fixed clover clip. For each remaining approximation of row-operator norm $\delta$ the error is $O_{\rm clip}(N^3\delta)$. Passing to the diagonal in the unitary spatial Fourier basis costs at most this trace norm, since $\sum_i|(e_i,Ae_i)|\le\|A\|_1$ in an orthonormal basis (use a diagonal unitary in trace duality). For pairings of transposed plane waves the conjugate basis is also orthonormal and gives the same bound. After integration each finite-range product gives a trigonometric polynomial of fixed range by spatial translation invariance. Each coefficient converges to the corresponding flat-row Maxwell mean by the rooted marginal, bounded clipping and local flatness. This finite polynomial comparison is uniform in the tested momentum, for each fixed approximation. The identical approximations in the flat vacuum recover its exact spectral projector and coherent factors.

To remove the clip, the norm of a divided clover times a normalized plane wave, squared, is bounded by a fixed multiple of the spatial average of the squared divided clovers. For the discarded part take the spatial average restricted to the clipping tail. These bounds hold on each slice configuration, independently of the plane-wave momentum. Their expectations are bounded and tend uniformly to zero for the tail, by (3). Cauchy–Schwarz with $0\le C\le I$ and the uniform bounds on the two coherent row factors proves both removal in supremum over momentum and the uniform integrated bound in (1). The same clipping removal holds in the free Gaussian law. Sending first $N\to\infty$, then the finite-range error to zero and finally the clipping radius to infinity gives the mean absolute error in (1). The supremum bound gives every finite power $r$.

## The massive symbol and a rational lower bound

Use $\widehat q_i=2\sin(q_i/2)$ and $h_i=\cos(q_i/2)$ for four-momentum coordinates on $[-\pi,\pi]^4$. For each spatial plane $ij$, its single-color four-leaf covariance density is $h_i^2h_j^2(\widehat q_i^2+\widehat q_j^2)/|\widehat q|^2$. The diagonal value at the single zero of the denominator has zero integral. Put $w=\sum_{i\ \mathrm{spatial\ axes}}(1-\cos k_i)$, $B=1+m+w$, and $s=\sum_{i\ \mathrm{spatial\ axes}}\sin^2 k_i$ at $\boldsymbol k=\boldsymbol p-\boldsymbol q$. The temporal integral of the free Wilson scalar equals
$$
 \int_{-\pi}^\pi\frac{B-\cos t}{B^2+1+s-2B\cos t}\frac{dt}{2\pi}
   =\frac1{2B}\left[1+
       \frac{B^2-1-s}{\sqrt{(B^2-1-s)^2+4B^2s}}\right].             \tag{5}
$$
Indeed separate the numerator into the denominator divided by $2B$ and the remainder $(B^2-1-s)/(2B)$. Integrating the reciprocal denominator by the half-angle substitution gives the reciprocal square root in (5). The gap at this mass keeps it nonzero. The temporal vector term integrates to zero by oddness. In the spin trace the spatial vector terms vanish since the two magnetic blades contain only spatial indices and the projected trace with one spatial vector vanishes, also with the external $\gamma_0$. The scalar trace of the projected product of a magnetic blade adjoint and another magnetic blade is two on the same plane and zero on distinct planes. Thus $G^{\rm free}_{BB}(0,\boldsymbol p)$ equals six times the sum over the three spatial planes of the integral of their single-color density times (5) against $d^4q/(2\pi)^4$. The six counts two projected spins and three adjoint colors, in the [original normalization](physical_matsubara_spin_gram.md#the-original-spacetime-sources).

The bracket in (5) is nonnegative. Set $v_i=1-\cos k_i$. For $w\ge1$ one has
$$
 B^2-1-s=w^2+\sum_{i\ \mathrm{spatial\ axes}}v_i^2+2m(1+w)+m^2
 \ge 1-14/2592>0,\qquad 0<B\le7 .
$$
Consequently (5) is at least $1/14$ there. For plane $ij$ restrict its integral to $\cos(p_l-q_l)\le0$ on the remaining spatial axis $l$. This gives $w\ge1$ on one half of that coordinate circle. Bound $|\widehat q|^2\le16$. The remaining numerator has mean $1/2$ in $q_i,q_j$, since the means of $h_i^2\widehat q_i^2=\sin^2q_i$ and of $h_j^2$ are both $1/2$. Each plane therefore contributes at least $1/(14\cdot64)$. Multiplying by $6\cdot3$ gives $9/448$. Equation (1) implies in particular that for each $d<9/448$ the fraction of physical spatial momenta with $\operatorname{Re}(\sigma G_{\sigma,BB}/g^2)<d$ tends to zero.

## The magnetic transfer transition mass at every spatial momentum

Let $B_r(\boldsymbol p)$, $r=1,2$, be the two lower magnetic operators of the [ordered magnetic identity (1)–(2)](ordered_magnetic_norm.md) with the unit spatial plane wave. Write $\omega_N$ for the physical thermal state. In the transfer eigenbasis the total positive mass of the transition weights from both orders is exactly
$$
  \sum_{r\;\mathrm{two\ spin\ outputs}}
    \omega_N\!\left(\{B_r(\boldsymbol p),B_r(\boldsymbol p)^*\}\right)
 =\sum_{r,i,j\;\mathrm{outputs\ and\ transfer\ states}}
       (w_i+w_j)|(B_r(\boldsymbol p))_{ij}|^2,qquad
 w_i=\frac{\lambda_i^N}{\operatorname{Tr}T^N}.                       \tag{6}
$$
Here $\lambda_i$ are the positive physical transfer eigenvalues with their multiplicities. After division by $g^2$ the left side converges **uniformly in every spatial lattice momentum**, including zero, to
$$
 6\sum_{i<j\;\mathrm{spatial\ planes}}\int
     \frac{h_i^2h_j^2(\widehat q_i^2+\widehat q_j^2)}
          {|\widehat q|^2 B(\boldsymbol p-\boldsymbol q)}
                \frac{d^4q}{(2\pi)^4}\ \ge\ \frac9{112}.            \tag{7}
$$
Indeed the ordered anticommutator equals the spin trace of the gauge multiplier $h B_m^{-1}h^*$, with $h$ the actual two magnetic coefficient rows and $B_m=(4+m)I-\sum_i(T_i+T_i^*)/2$ the spatial occupation matrix. The matrix $B_m$ acts trivially on spin. The Pauli trace of each unequal blade pair vanishes even at complex spatial phase. Uniformly approximate $B_m^{-1}$ by a polynomial using $1+m\le B_m\le7+m$. The thermal trace error divided by $g^2$ is bounded by the uniform approximation error times $g^{-2}\mathbb E\operatorname{Tr}(hh^*)=O(1)$, independently of the tested momentum. At every fixed degree only finitely many spatial displacements enter. Their expectations converge by (3), rooted Maxwell convergence and removal of the two clips, so the whole polynomial comparison is uniform in momentum. The same approximation in the flat gauge model gives the denominator in (7). Use $B\le7$ and the unconditioned plane mean at least $1/32$ established above to get $18/(7\cdot32)=9/112$.

There is also exact nonnegativity for both actual coincident coefficients $\sigma G_{\sigma,BB}(0,\boldsymbol p)$ at every physical momentum and period. In the [pinned two-spinor convention (2)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md), the lower diagonal block of $\lambda\lambda^T C$ is $\psi\bar\psi$, and its upper block is $\epsilon(\psi\bar\psi)^T\epsilon^*$. The minus from Grassmann reordering combines with $\epsilon^*=-\epsilon$. On a fixed slice the complete normalized coherent map of $\psi_i\bar\psi_j$ is $F^{-1/2}c_i F c_j^*F^{-1/2}$ in the original $D_W$ units. Its expectation in the conditional state is a positive Hermitian matrix on site, spin and color. Matrix transpose and conjugation by the spin unitary $\epsilon$ preserve positivity, including for plane waves with opposite phase in the transpose. Magnetic blades preserve each temporal spin. Their adjoint appears at the conjugate end after removing the exterior spin sign, as in the original contact identity. This proves the finite-cutoff assertion. The two orderings in (6) are the ordered transfer pair; the coherent coincident upper and lower Grassmann blocks both use the single displayed coherent map.

## The original magnetic row at all thermal frequencies

Write $p=(2l+1)\pi/N$ for an antiperiodic frequency, reduced to $(-\pi,\pi]$. Use the Fourier convention $e^{-ipt}$ on the $N$ original time slices. For either spin and every spatial momentum the following estimates use the actual signed thermal source, including its coincident value:
$$
 \begin{aligned}
  |\widetilde G_{\sigma,BB}(p,\boldsymbol p)|
   &\ge \tfrac12 |\sin(p/2)|\,\sigma G_{\sigma,BB}(0,\boldsymbol p),\\
 \operatorname{Re}\big(\sigma\widetilde G_{\sigma,BB}(p,\boldsymbol p)\big)
   &\ge \tfrac14\sigma G_{\sigma,BB}(0,\boldsymbol p)
                                  &&(\cos p\le0,\ N\ge2).
 \end{aligned}                                                       \tag{8}
$$
In particular for each $d<9/448$, outside $o(N^3)$ spatial momenta **simultaneously in all temporal frequencies and both spins**, the first right side is at least $g^2d|\sin(p/2)|/2$ and the second is at least $g^2d/4$. The number of excluded spatial modes is independent of the frequency choice.

Indeed let $R=\lambda_j/\lambda_i$ and give it weight $(w_i+w_j)|(B_r)_{ij}|^2$, summing the two spin outputs in (6). A spatial phase may reverse according to which of the two coherent spin blocks is tested. In the forward orientation the ordered two-point function for $0\le t<N$ is
$$
 M(t)=\sum_{r,i,j\;\mathrm{outputs\ and\ transfer\ states}}
                w_i |(B_r)_{ij}|^2 R^t .
$$
For clarity on the seam, insert the lower coherent row $B_r$ and its adjoint in the original time-ordered trace. At $t=0$ the complete coherent map gives $B_rB_r^*$, including for the transposed upper block. At $1\le t<N$ the forward spin block gives $M(t)$, while the opposite spin block of the Wilson inverse gives $-M(N-t)$ with the reversed spatial phase. This follows by exchanging the two Grassmann marks and cycling the trace; the magnetic blades commute with the temporal projectors. Thus each spin block after the exterior sign is removed has, up to conjugation, the transform
$$
 F(p)=\int\frac{d\nu(R)}{1-e^{-ip}R},\qquad
        M(0)=\int\frac{d\nu(R)}{1+R^N}.
$$
Here $\nu$ is the positive transition measure just specified. The finite geometric series uses $e^{-ipN}=-1$ and $w_iR^N=w_j$; the opposite orientation gives its conjugate because the reversed block has the same positive coincident term. All Gaussian insertions and the thermal trace are those of the interacting regulator.

Put $z=e^{-ip}$. Then
$$
 \operatorname{Re}\frac{1-z}{1-Rz}
   =\frac{(1-\cos p)(1+R)}{|1-Rz|^2}
    \ge\frac{1-\cos p}{1+R},\qquad
 \frac1{1+R}\ge\frac{1}{2(1+R^N)} .
$$
The second inequality follows separately on $R\le1$ and $R\ge1$. Multiply, integrate, and use $|1-z|=2|\sin(p/2)|$ to obtain the first assertion of (8). For $\cos p\le0$ the real part of $(1-Rz)^{-1}$ is at least $(1+R)^{-2}$, which is at least $1/[4(1+R^N)]$ for $N\ge2$ on the same two ranges. This proves the second assertion. Conversely $|1-Rz|\ge|\sin(p/2)|(1+R)$ so (6)–(7) bound $|\sin(p/2)\widetilde G_{\sigma,BB}|/g^2$ uniformly at all physical frequencies and spatial momenta.

## Uniform transfer energy and the prescribed physical time

At the fixed negative endpoint there are $c_m>0$ and $A_m>1$, independent of the spatial momentum and of all sufficiently large periods, for which the measure in (6) obeys
$$
   \nu([A_m^{-1},A_m])\ge c_m g^2,\qquad
   G_{\sigma,BB}(t,\boldsymbol p)\ge
      \frac{c_m}{2}g^2 A_m^{-\max(t,N-t)}
                \quad (1\le t<N,\ \sigma=\pm1).                     \tag{9}
$$
In particular the original projected diagonal at $t=N/3$ and $\boldsymbol p=0$ is at least $c_mg^2 A_m^{-2N/3}/2$. The divided measures are uniformly tight in $|\log R|$. Every spatial momentum, including any exceptions in (1), obeys
$$
  |\widetilde G_{\sigma,BB}(p,\boldsymbol p)|\ge c'_m g^2|\sin(p/2)|,
  \qquad
  |\operatorname{Im}\widetilde G_{\sigma,BB}(p,\boldsymbol p)|
                 \ge c'_m g^2 |\sin p|,
  \qquad
  \operatorname{Re}(\sigma\widetilde G_{\sigma,BB})\ge c'_m g^2
                                      \quad(\cos p\le0).             \tag{10}
$$

**Electric-cut row estimate.** Use the potential multiplier $A=(vF)^{1/2}$, the electric convolution $K_\beta$, $Y=K_\beta^{1/2}A$ and the normalized positive electric state $\omega_L$ from [(3) of the electric-cut calculation](fixed_negative_electric_gluino.md#the-canonical-state-in-the-electric-representation). For every fixed local polynomial $u$ in link matrices and canonical rows with bounded coefficients, both differences $K_\beta^{\pm1/2}uK_\beta^{\mp1/2}-u$ and their adjoints have mean squared norm $O_u(1/\beta)$ in this state. Here the mean squared norm of $X$ is $\omega_L(X^*X)$. Indeed on each of the finitely many joint spin shifts, for $\max_e d_e\le\beta$ the Bessel ratio minus one is bounded in magnitude by $C_u(1+\max_e d_e)/\beta$ by the adjacent-ratio estimates. The [electric energy bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md) gives $\mathbb E\min(d,d^2/\beta)\le C_m$ on each bond. Above this cutoff the shift ratios in either direction are bounded by a fixed power of $1+\max_e d_e/\beta$; the [fixed-negative moment bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md) gives $\mathbb E[(d/\beta)^j\mathbf1_{d>\beta}]=O_{j,m}(1/\beta)$ for every fixed positive integer $j$. Use the bond attaining the maximum for this estimate. Each fixed-shift operator is bounded before the ratio and its distinct input sectors have orthogonal outputs. These bounds also apply to a single colored local row in the full trace with the physical projector on the outer state.

Each real color component $h$ of an original magnetic clover obeys $\omega_L(h^2)=O_m(1/\beta)$. To see the rate, sum over its three colors to get an invariant observable. In the trace identity (3) just cited, $F$ commutes with their squares. Moreover $K_\beta^{1/2}h^2 K_\beta^{-1/2}=(h+D)^2$ with both $D,D^*$ of mean squared norm $O(1/\beta)$ by the preceding estimate. This identity may be checked on finite spin sums, where all products are defined; the polynomial moment bounds give convergence in the thermal traces. The sum of these squares on the potential cut is $O(1/\beta)$ by (3) here. Cauchy–Schwarz bounds the cross terms on the electric cut by $C\beta^{-1/2}(\sum\omega_L(h^2))^{1/2}$ and the $D^2$ terms by $C/\beta$. Solving the resulting scalar quadratic inequality proves the claim. Thus, if a local odd row $u_x$ is a finite polynomial with one undivided magnetic clover factor at $x$ multiplying bounded gauge coefficients and bare canonical rows in a fixed patch, then
$$
  \omega_L(U_x^*U_x+U_x U_x^*)=O_u(1/\beta),
  \qquad U_x=K_\beta^{-1/2}u_x K_\beta^{1/2}.
$$
Indeed the unshifted row and its adjoint have this bound by the clover square, and their conjugation differences by the electric spin estimate.

For $U=N^{-3/2}\sum_{x\;\mathrm{spatial\ sites}} e^{i\boldsymbol p\cdot x}U_x$, one has $\omega_L(U^*U)\le C_u/\beta$ uniformly in the tested momentum. Color the bounded-degree overlap graph of the spatial patches with a fixed finite number of colors. On each color class distinct rows and adjoint rows anticommute, since their gauge and fermion supports are disjoint. Conjugation by the product convolution retains these supports. On the common finite-spin core the anticommutator of the class sum is therefore the sum of its local anticommutators divided by $N^3$. Its two ordered squares are positive. Summing the classes by the Hilbert-space triangle inequality in thermal mean proves the bound, with the number of colors absorbed in $C_u$. Finite-spin moments justify taking the limit of the core inequalities. This step retains the oscillating spatial wave without a spatial-volume loss.

**Both transfer tails.** Polar decomposition gives $Y=W T^{1/2}$ for a unitary from the potential to the electric representation on the physical space. For a bounded physical row $O$, the conjugation relevant to upward transition cost is
$$
  W T^{-1/2} O T^{1/2} W^*
   =K_\beta^{-1/2}(A^{-1} O A)K_\beta^{1/2}.                        \tag{11}
$$
For the finite polynomial in the middle this identity is a quadratic-form identity, first using $Y^*$ and its inverse on their natural domains. More explicitly, $(Y^*)^{-1}O Y^*$ agrees with the right side on finite-spin vectors after the outer $A$ factors cancel. Finite spin shifts have at most polynomial growth by the Bessel bounds. The right side, closed on finite-spin sums, is defined on every vector of the form $L^{1/2}f$: the rapidly decaying electric kernel in $Y$ regularizes every finite polynomial in the spins, and $L^{1/2}=YW^*$. It therefore acts on every positive-$L$ eigenvector, which suffices for the thermal spectral sum. In (11) its mean squared norm is exactly $\sum_{i,j}w_j R|O_{ij}|^2$ over the transfer states.

For an adjoint magnetic row $O=B_r^*$, $A^{-1} O A$ is exactly the original finite-range creation row with its undivided clover coefficient by (6) and the source map. The electric-cut estimate gives a uniform bound $C_m g^2$ on this moment. Interchanging $i,j$ this bounds $\sum w_i R^{-1}|(B_r)_{ij}|^2$. For $O=B_r$, its middle row is $F^{-1}(h c)F$, where $h$ denotes the full spatial wave of undivided clover coefficients. The conjugation of the canonical columns by $F^{-1}$ is the uniformly bounded matrix $S^{-1}$. Approximate it in operator norm within $\delta$ by a fixed finite-range gauge polynomial as above, leaving $h$ in place. Conjugate the new middle row back by $A$ to get $O'$. The canonical row norm after conjugating back grows by at most $\|S^{1/2}\|$; the gauge scalar cancels. The anticommutator of the error and its adjoint is its squared row norm times the identity. Its expectation is at most $C_m\delta^2\mathbb E_T\|h\|^2\le C_m\delta^2g^2$, uniformly in the spatial momentum. This is also the error's whole transition mass in (6). The exact row $O'$ has middle part of the finite polynomial form above and satisfies $\sum w_jR|O'_{ij}|^2\le C_{m,\delta}g^2$.

For $R>H\ge1$ use $w_i+w_j\le2w_j$ and $|O_{ij}|^2\le2|O'_{ij}|^2+2|(O-O')_{ij}|^2$. For $R<H^{-1}$ use $w_i+w_j\le2w_i$ and the adjoint estimate. Summing the two spin outputs gives
$$
 g^{-2}\nu\{R>H\ \text{or}\ R<H^{-1}\}
   \le C_m\delta^2 + C_{m,\delta}/H .
$$
The total mass has the uniform positive lower limit in (7). Fix first small $\delta$ and then large finite $H=A_m$ to retain positive mass in this band. Since $R^t/(1+R^N)\ge A_m^{-\max(t,N-t)}/2$ there, both original temporal orientations give (9); in the reversed orientation the coherent spin factor cancels the Grassmann minus at nonzero time. For (10) use the pointwise real part of $(1-z)/(1-Rz)$ from (8), the common sign and magnitude $R|\sin p|/|1-Rz|^2$ of the imaginary part, and $\operatorname{Re}(1-Rz)^{-1}\ge(1+R)^{-2}$ when $\cos p\le0$. Integrate on the retained interval with its uniform mass. The electric–magnetic product in the Ward numerator is still required at $t=N/3$.

**Uniformity in the complete bare-mass cap.** Equations (9)–(10) hold with a common $A_m,c_m,c'_m$ for all $|m|\le1/2592$, even when $m$ depends on $N$. Indeed (2) compares each curvature tilt with the flat Fock norm at the *same* mass, and the Fock-frame and one-link estimates are uniform on this compact interval. The pressure difference cancels this norm exactly, so (3) and the spatial Maxwell and square-integrability conclusions hold along every such sequence. The argument for (7) requires only this spatial law and the uniformly bounded inverse $B_m^{-1}$; its limiting mass is at least $18/[32(7+1/2592)]$ along any convergent mass subsequence. No spectral gap of the flat Fock *conjugation* is needed for (7), (9) or (10). The polynomial approximation to $S^{-1}$ needed in the tail bound uses its uniform upper and inverse norms, including at zero mass. The fixed-spin energy estimates use the uniform compact-mass pressure comparison and the same component-clipping recursion, whose coefficients are uniform in this interval. A contradiction sequence followed by compactness of the masses proves the common constants. Thus these physical-time and thermal-frequency bounds apply on the entire original mass search interval.

At the Ward time the energy truncation can therefore be made with an error relative to the actual magnetic diagonal. For $|s|\le1$, $t=N/3+s$, and $L>2\log A_m$,
$$
 \frac{G_{\sigma,BB}^{\{|\log R|>L\}}(t,\boldsymbol p)}
      {G_{\sigma,BB}(t,\boldsymbol p)}
 \le C_{m,L}\exp[-N(L-2\log A_m)/3].
$$
Indeed the thermal weight $R^t/(1+R^N)$ of the discarded transitions is at most $e^{-L\min(t,N-t)}$. Its integral has total mass at most $C_mg^2$ by (6)–(7). Divide by (9). The numerator bound for the symmetric discrete derivative of the discarded part follows from the same estimate at $s=\pm1$, in units of $G_{\sigma,BB}(N/3,\boldsymbol p)$ using (9) there.
