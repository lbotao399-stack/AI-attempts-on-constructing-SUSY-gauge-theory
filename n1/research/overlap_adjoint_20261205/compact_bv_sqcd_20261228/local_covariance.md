# A nonzero contact and a vanishing three-equation term

Use the [local comparison](local_ward.md) with all its inputs. Work in **source order**. Below $\beta=\beta_{\rm bare}$ and $a$ denotes the mesh. Write $a_{\rm tr}$ for the translation coefficient called $a$ in [Modulus (1)](../overlap_absolute_modulus_dec27.md).

## 1. An original current against one local equation

Take one component of the original normalized clover current $\mathscr S=Z_N S_\mu[f]$ in [Current (1)](../overlap_original_current_matrix_dec27.md) and [Supercurrent (7)](../overlap_supercurrent_separated_dec25.md). In [the plane convention (1)](../ward20_current_and_defect.md) put
$$
 d_N=\frac{\sqrt a\,g_0 Z_N}{h_Nt_N},\qquad
 Y_p=F_{\rho\sigma}/g_0,\qquad R_p=\gamma_\rho\gamma_\sigma\gamma_\mu,
                  \qquad p=(\rho,\sigma),\quad \rho<\sigma .
$$
Then $d_N$ is positive and bounded above and below on the late selected trajectory, with ordered limit $\sqrt{a_{\rm tr}}/(2|\kappa|)$ by Modulus (1)–(3). In centered letters
$$
       \mathscr S=d_N\sqrt a\sum_{v,p,b}
                         f(av) R_p Y_p^b(v) X^b(v).
$$
The spin row $f$ can project onto either output chirality. Use an equation row with column $a^{3/2}w(av)h_{j,v}^b$ on the incoming spin and color. Each profile carries the antiperiodic lift of its spin slot. At empty output the equation label can occur only in the direct shift of the one centered letter, by [the polynomial (1)](local_ward.md#2-source-convention). Neither singleton has an empty reading. The operator change is absent here. Thus in order $\alpha\,\xi$ the full scalar subtraction is
$$
 K_{\mathscr S E_j}
   =\frac{d_N}{a^2}\ a^4\sum_{v,p}
            f(av) R_p C^{-1}w(av)\,
                      \mathbb E_0[Y_p(v)\cdot h_{j,v}].              \tag{1}
$$
In field order this coefficient has the opposite sign. Formula (1) uses the **whole unmarked** original sea, including saturation, without an inverse on a single gauge configuration.

For an ordinary row in units $a^{5/2}$ the same formula with $d_N/a$ holds if its centered letter has the same chirality as the one in the current. Indeed the additional term pairs two centered letters of charge two modulo four and has zero empty reading by [the charge rule](../overlap_supercurrent_separated_dec25.md). For the other chirality the centered term belongs to the subtraction, even when the direct piece is zero.

## 2. The leading size and the subtracted answer

Take $h_j=Y_{12}$. Choose $f=\phi f_0$, $w=\phi w_0$ on a common spin chart where $\phi$ is a smooth nonzero real bump. The matrix $R_{12} C^{-1}$ is invertible and exchanges the conjugate input chirality with the opposite output chirality, since $\Gamma^T C=C\Gamma$ and $R_{12}$ is odd in the Clifford generators. Thus $f_0 R_{12} C^{-1}w_0=1$ is possible with a single input chirality. With $\kappa_F$ the one-color clover variance called $\kappa$ in [Moments (2)](../overlap_spectrum_moments_dec25.md), (1) gives
$$
       \frac{a^2}{d_N}K_{\mathscr S E_j}
                =3\kappa_F\int \phi^2\,d^4x
                      +O_{d,\phi}(\beta^{-1/60}+a).                 \tag{2}
$$
This uses the common-plane means, vanishing limiting cross means and one Riemann sum. The same conclusion holds with $a/d_N$ for the specified ordinary contact. The ratio in Current (1) gives the corresponding coefficient for the $\sharp$ projection of the conserved combination. No comparison of a divergent scalar with a finite contact by just its engineering dimension is involved.

The **unmodified** measured pair diverges in variation since the constant test and the empty exterior coefficient read (2). After subtracting (1) times the unmarked vector measure, [comparison (5)](local_ward.md#4-comparison) bounds the pair itself by $C_{\epsilon,t,d}a^{1-\epsilon}$ in variation. There is no single local label in the limiting factor. The ordinary statement uses the corresponding ordinary subtraction. This explains why multiplying only by $a^2$ to obtain a leading answer and renormalizing the unscaled observable are different operations. The error in (2) cannot justify using just its leading term in the latter operation.

## 3. Exact numerical enclosure

For normalized uniform momenta on the four-torus let $x_j=\cos^2(k_j/2)$, $r=\sum x_j/4$, $A=(2-x_1-x_2)/4$, $H=A/(1-r)$ off the null point. Then $\kappa_F=\mathbb E[x_1x_2 H]$. In particular $\kappa_F\ge\mathbb E[x_1x_2 A]=1/32$. For every integrable radial polynomial $P(r)$ exchange the two pairs of axes to obtain $\mathbb E[H P(r)]=\mathbb E[P(r)]/2$. Choose
$$
      p(r)=\left(U_{k-1}(r)/k\right)^8,\qquad
      q(r)=\frac{1-p(r)}{1-r},\qquad k=96 ,
$$
where $U_j$ is the second-kind Chebyshev polynomial. Both are polynomials since $U_{k-1}(1)=k$. We need only $p\ge0$ for the enclosure. Use $0\le 1-x_1x_2\le4(1-r)$ to get
$$
 \begin{split}
    B&=\mathbb E[x_1x_2 A q(r)]+\tfrac12\mathbb E[p(r)],\\
    B-2\mathbb E[(1-r)p(r)]&\le\kappa_F\le B,\\
      0.256745912839985&<3\kappa_F<0.256745912840993.               \tag{3}
 \end{split}
$$
[The exact calculation](clover_interval.py) uses the recurrence $U_{j+1}=2rU_j-U_{j-1}$, $U_{-1}=0,U_0=1$. If $b_{i,n}=\binom{2(n+i)}{n+i}$, the binomial convolution $b_i*b_j*b_0*b_0$ at $n$ equals $16^n4^{i+j}\mathbb E[x_1^i x_2^j r^n]$ by the multinomial formula. This uses $\mathbb E x^l=\binom{2l}l/4^l$ on a single axis. Only $(i,j)=(0,0),(1,1),(2,1)$ enter. Intermediate cancellations are done on integers. No numerical error estimate on a singular quadrature cell is needed.

## 4. The pure equation triple

For any one $U_9$ and three Table equations with bounded profiles,
$$
                      |K_{U_9EEE}|\le C_d\beta^{-1/2}.             \tag{4}
$$
Here too the output used to compute $K$ is the original empty one. The joint correction removes all equation pairs. Each remaining equation has to hit a physical letter. Thus an added vertex for $U_9 E$ gives zero with the remaining two equations, since it is set aside from direct shifts. In the log, complementary pieces to a pair are also zero. The only possible contribution is the three direct shifts of a cubic. Apply [Triple (2)–(3)](../overlap_ward_contact_triple_dec28.md) with the chosen charge projections, the indicated sign for each row, and mask one. Each of the six orders is bounded at offsets $l,m$ by
$$
   C d_N g_0 a^4 e^{-c(|l|+|m|)}
       \sum_v\mathbb E_0\!
         \left[|h_{i,v}|\,|h_{j,v+l}|\,|h_{k,v+m}|\right].
$$
This follows from $Z_N g_0^2/(h_Nt_N)=d_N g_0/\sqrt a$ and the three factors $a^{3/2}$. The chain estimate is uniform in the gauge variables, including across a spin cut. Hölder, the moment bound below and $g_0=2/\sqrt\beta$ prove (4).

**Moment bound.** For each fixed $m\ge1$ all sixteen columns have $\sup_{v,N}\mathbb E_0|h_{i,v}|^m<\infty$ at fixed selected period. Bounded polar and frame columns are immediate. For the scaled clover and scaled face use the following two steps, because the pressure bound by itself is a volume estimate.

* Set $S_N=\exp((\log\log y)^2)$ and $T=S_N^2=\beta^{o(1)}$. At a given site on the absence of flags on its fixed stencil, the scaled columns have norm $\le C S_N$ by the fine threshold $\tau(y)\le C y^{-1/2}S_N$ of [Passage section 3](../overlap_joint_schedule_passage_dec26.md). The empty component of [Retained (1)](../overlap_joint_schedule_variation_dec26.md) with no coordinates and one flag bounds the complementary probability by $C_{t,d}e^{-S_N^{3/2}}$ after summing the finite choices. Everywhere the norm is $\le C\sqrt\beta$. Replacing the power by $\psi(u)=\min(|u|,T)^m$ therefore costs $o(1)$ in its single-site mean.
* Use translation invariance of the unmarked vacuum, moving a seam by diagonal spin signs, to estimate the mean of the clipped power by its volume average. In the proof of Moments (2) take the same good tiles of side comparable to $B_0=\lfloor\beta^{1/12}\rfloor$ and $\delta=\beta^{-1/60}$. Both the bound and the Lipschitz constant of $\psi$ cost $\beta^{o(1)}$. The omitted fraction costs $C\beta^{o(1)}(\delta^2+B_0^{-1})=o(1)$ except on the pure exceptional event of that proof. Linearization on the good interiors costs $C\beta^{o(1)}/B_0$. For any selected good tiles the expectation of the remaining Gaussian average is bounded by $C_m$ since the Gaussian face map has bounded norm. Its Lipschitz constant in independent normals is at most $C\beta^{o(1)}/\sqrt{V}$, $V=(d/a)^4$, by the same incidence bound. Gaussian concentration at fixed excess has exponent at least $cV\beta^{-o(1)}$. The mask and open comparison log costs $CV(1+\log\beta)/B_0+C(1+\beta)V^{3/4}$ are $o(V\delta^4)$. Hence the pure probability that the clipped average exceeds $C_m+2$ is at most $C e^{-c V\delta^4}$, including the omitted event. The log second moment of the unmarked vacuum density relative to pure gauge is at most $C V(1+\log\beta)^{33}\beta^{-3/2}$ by [Corner (1)](../overlap_corner_pressure_dec19.md). Cauchy–Schwarz transfers this exceptional bound with a smaller constant in the exponent. Multiplying by the possible clipped value $\beta^{o(1)}$ still gives $o(1)$.

These steps concern only the positive empty law. The other measured coordinates have already been controlled by transfer before any use of (4).
