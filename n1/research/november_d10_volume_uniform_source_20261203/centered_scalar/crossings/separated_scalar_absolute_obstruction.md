# A finite-volume obstruction to bounding the centered scalar at fixed gauge links

Local research for Renko6626, Issue #301, Wilson–Majorana D10. Derivation and replay by OpenAI Codex. The scalar here is the mass derivative of the original single oriented Majorana Pfaffian on a cubic lattice, with periodic space and antiperiodic time. The frozen input main is `496b64b7c802cf87e13431a8b22630ea45a352a2`. The crossing and scalar-transfer inputs below are read at `08bc3c13cca38c738da264e87c6c21c447b149ab`.

## Statement

Fix $3\mid N$, $N\ge36$, $V_s=N^3$, finite $\beta>0$, and $-1/2592\le m<0$. Put $x=1+m$, $a=\ell/N$. For distinct real source parameters $s,t$ introduce diagonal site masses

$$m_{ly}(s,t)=x\exp[s f_{ly}+t g_{ly}]-1,\qquad
 f_{ly}=a b(al)\varphi(ay),\quad g_{ly}=a c(al)\varphi(ay).$$

Here $\varphi$ is a real smooth compact physical spatial test and $b,c$ are real smooth temporal tests with disjoint supports on the temporal circle. Assume that the sampled spatial average $\bar\varphi=V_s^{-1}\sum_y\varphi(ay)$ and the two sampled time integrals $a\sum_l b(al), a\sum_l c(al)$ are nonzero. Require two consecutive time layers outside both supports. Fixed disjoint compact physical time intervals with a positive gap allow this at every sufficiently fine cutoff. Nonnegative nonzero bumps satisfy the nonzero-sampling conditions at every sufficiently fine cutoff. For an individual slice mark, replace $a b(al)$ by its Kronecker weight. This convention recovers the slice insertion $U^*\mathrm d\Gamma((xB^{-1/2}\varphi B^{-1/2})^{\mathsf T})U$ of the pinned susceptibility calculation.

Write $p(U;s,t)$ for the original oriented Pfaffian and use $p,p_f,p_g,p_{fg}$ for its value and derivatives at $(0,0)$. Let $d\nu_\beta$ denote normalized Wilson pure-gauge Haar weight and $d\mu_{\rm abs}=|p|d\nu_\beta/\int|p|d\nu_\beta$. Wherever $p\ne0$, define

$$J_{fg}(U)=\partial_s\partial_t\log|p(U;s,t)|\big|_{0,0}
=p_{fg}/p-p_fp_g/p^2.$$

Then $\int|J_{fg}|\,d\mu_{\rm abs}=+\infty$ on **each** sign of $p$. On a regular crossing neighborhood its restricted tail on each sign is comparable above and below to $L^{-1}$ as $L\to\infty$. Moreover the complete scalar numerator centered by the original **global signed means**, divided by $|p|$ as in absolute-sea reweighting, has infinite **second** absolute moment on either sign. Its first absolute moment is finite. A three-layer adjustment below extends both conclusions to arbitrary nonzero temporal smears with disjoint supports, including those with vanishing temporal mean. Every constant in these tail comparisons can depend on $N,\beta,m$ and the tests. No cutoff lower bound on the frequency of near-zero fields is used.

## Two separated mass derivatives at one regular zero

Use the two-layer split in the pinned crossing proof, lines 30–58. The compatible torus, mass and spin structure match its hypotheses. Translate the chosen pair of adjacent split layers into the temporal gap and label them 0,1. Temporal translation across the AP seam is implemented by a spin-field change of variables and preserves the scalar Pfaffian and its derivative. The spatial links on each layer are translation invariant. On the resonant conjugate color-spin sectors the AP phase has already been extracted in the proof, yielding a periodic two-spin recurrence. The remaining invariant block is invertible. The original field remains on the unrestricted link space throughout. [Pinned regular zero](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L30-L58)

At the crossing let $u=1+m+1-\cos\theta>0$. A spatially constant change of bare mass on an unmarked layer $l$ changes its value $u_l$ by the same amount. The two split matrices stay fixed, and every other layer has step $\mathrm{diag}(u_l^{-1},u_l)$. Thus the original formula applies with $z=\prod_{l=2}^{N-1}u_l$. With the source's $X,Y,q$ the exact identities are

$$M=\begin{pmatrix}X/z&q/z\\-qz&Yz\end{pmatrix},\qquad XY+q^2=1,\qquad
 H(z)=\det(I-M)=\frac{q^2-(Yz-1)^2}{Yz}.$$

At either split root $Yz-1=\sigma q$ with $\sigma\in\{-1,1\}$ and $q\ne0$, so $\partial_{\log z}H=-2\sigma q\ne0$. Real spatially constant layer masses preserve the two reducing sectors. Their charged determinants coincide and each is $H$ times a nonvanishing pivot product. The square of the oriented Pfaffian is their product times the invertible complementary determinant and a nonzero convention constant. Hence locally in those layer masses $p=K H$ with smooth nonzero $K$ and fixed orientation. One justification is to take the local analytic square root of the nonzero real squared-unit factor, then use the analytic identity theorem on either sign branch. In particular the common prefactor is evaluated only at the unperturbed root in a first derivative.

At that particular link configuration, spatial translation makes $\partial p/\partial m_{ly}$ independent of $y$ at each fixed $l$. This follows by translating the original finite Pfaffian before differentiating. It holds even at its zero, since $p$ itself is analytic. Consequently a general real spatial source contributes its spatial average times the spatially constant slice derivative. The exact equalities at the crossing are

$$p_f=K(-2\sigma q)\frac{x}{u}\,\bar\varphi\,a\sum_l b(al),\qquad
 p_g=K(-2\sigma q)\frac{x}{u}\,\bar\varphi\,a\sum_l c(al).$$

Both are nonzero. This step uses only a first derivative on each source; the spatially varying two-source deformation need not preserve the reducing sectors. The mixed derivative $p_{fg}$ is a smooth undivided Berezin coefficient. The original logarithmic mass-coordinate contact is proportional to $f_{ly}g_{ly}=0$. The exact equal-slice hole excess also contributes zero for these separated marks. [Pinned contact identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md)

## Integrability threshold and physical normalization

The regular gauge derivative in the crossing proof makes $r=p(U)$ a real smooth local coordinate. On a smaller product box in $(r,y)$ with positive tangential volume, $|p_fp_g|$ is bounded above and bounded away from zero, $|p_{fg}|$ is bounded, and the Haar–Wilson Jacobian is bounded above and below by positive constants. Taking a sufficiently small interval on either side of $r=0$ gives

$$c|r|^{-2}\le|J_{fg}|\le C|r|^{-2},\qquad c' |r|\,dr\,dy\le d\mu_{\rm abs}\le C'|r|\,dr\,dy.$$

The contribution of either half-box to the first absolute moment contains $c''\int_0^\delta dr/r$. Its tail is of order $1/L$ on either sign, and the restricted moment of order $v>0$ is finite precisely when $v<1$.

The finite physical mixed response on the one original signed history is

$$\partial_s\partial_t\log Z(0,0)=
 \frac{\int p_{fg}\,d\nu_\beta}{Z}
 -\frac{(\int p_f\,d\nu_\beta)(\int p_g\,d\nu_\beta)}{Z^2},
 \qquad Z=\int p\,d\nu_\beta>0.$$

This expression is finite at every cutoff. In a conditional split the terms containing $p_fp_g/p^2$ cancel algebraically before integration. Treating them separately as absolutely integrable terms fails in the original ensemble. In particular the obstruction supplies neither a divergence of its physical covariance nor an upper bound on the positive transfer measure $\int e^{-sE}d\nu_\varphi(E)$. It applies along any prescribed negative mass in the stated cap, without asserting existence or sign of a Ward root. Tests with zero sampled average can annihilate this particular crossing residue.

## The globally centered physical estimator also has an exact integrability threshold

Let $U_0$ be the original, unsplit homogeneous field at $1-\cos\theta=-m$. It has a four-dimensional reducing kernel, spanned by two spin vectors on each of the two charged plane-wave lines. The two colors are orthogonal, and each normalized spatially constant spin-color mode has site density $1/(NV_s)$. These statements follow from the exact Fourier isolation before the two-layer split. [Unsplit kernel and genuine isolation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L19-L32)

Let $P$ project on this kernel. On it, multiplication by $xf$ has compression $k_fP$ with $k_f=x(NV_s)^{-1}\sum_{l,y} f_{ly}$. Likewise for $g$. The cross-charge matrix elements vanish by color orthogonality, and all equal-charge diagonal entries have the displayed site density. Eliminate the invertible complement of $D_W$. The leading four-dimensional Schur complement is $(sk_f+tk_g)I_4+O((|s|+|t|)^2)$. Since $p^2$ equals the original Dirac determinant times a nonzero constant, real analyticity and the fixed orientation give

$$p(U_0;s,t)=K_0(sk_f+tk_g)^2+O((|s|+|t|)^3),\qquad K_0\ne0.$$

In particular at $U_0$ we have $p=p_f=p_g=0$, yet $p_{fg}=2K_0 k_fk_g\ne0$. The split configurations $U_\eta$ constructed at this same prescribed bare mass converge to $U_0$ as $\eta\to0$. For any finite real $c_f,c_g$, define the complete centered numerator

$$n=p_{fg}-c_f p_g-c_g p_f+c_f c_g p.$$

It is nonzero at sufficiently small nonzero split roots by continuity. Select the genuine signed physical means $c_f=\int p_f\,d\nu_\beta/Z$, $c_g=\int p_g\,d\nu_\beta/Z$. The physical response above is exactly $\int n\,d\nu_\beta/Z$ with this choice. Absolute-sea reweighting uses the random variable $Y=n/|p|$ and the finite overall constant $\int|p|\,d\nu_\beta/Z$. At a regular nearby split zero one has $|Y|\asymp1/|r|$ on a smaller product box. Its restricted tail on each sign is of order $L^{-2}$ and its restricted moment of order $v>0$ is finite precisely for $v<2$. Its first absolute moment on *all* configurations is finite because $n$ is continuous and the gauge space is compact. Its global second moment is infinite. This rules out a finite $L^2(d\mu_{\rm abs})$ estimate even for this complete, globally centered physical numerator divided by the absolute vacuum. The signed transfer trace remains a distinct representation.

## Real time profiles of zero mean

The following adjustment was proposed and independently checked by the OpenAI Codex review agent `/root/review`. It requires at least one unused free layer in addition to the two adjacent split layers. Choose $j$ where $b_j=b(aj)\ne0$, $k$ where $c_k=c(ak)\ne0$ and a third free layer $r$ where both vanish. The two temporal supports are disjoint. On the original spin-color construction vary the common spatial x- and y-link angle on each of these layers so that

$$u_j=u e^v,\qquad u_k=u e^w,\qquad u_r=u e^{-v-w}.$$

Here $u_i=1+m+1-\cos\theta_i$, with all other angles left as before. For each fixed negative mass these angles exist at sufficiently small real $v,w$, including at all sufficiently small split parameters $\eta$. Spatial translation invariance survives. On each layer the two transverse skew Wilson terms annihilate the same spin-color subspace for every common angle, and the transverse Wilson sum contributes $1-\cos\theta_i$ there. The reducing subspace and its conjugate persist, and the complementary block stays invertible by continuity at fixed $N,m$. The product $z$ and the split equation $Yz-1=\sigma q$ are unchanged. At $\eta\ne0$ the gauge zero remains regular, since varying one free angle gives a nonzero derivative through $\log z$. The formerly constant weights $(a/u)\sum_l b_l$ and $(a/u)\sum_l c_l$ become

$$a\sum_l b_l/u_l=(a/u)[\sum_l b_l+(e^{-v}-1)b_j],\qquad
 a\sum_l c_l/u_l=(a/u)[\sum_l c_l+(e^{-w}-1)c_k].$$

Arbitrarily small independent $v,w$ can make both nonzero, even if both temporal means vanish. This proves the conditional $L^1$ obstruction for these tests.

For the global $L^2$ conclusion take the **same** $v,w$ through the limit $\eta\to0$. At the now time-dependent unsplit field, $\prod_l u_l=1$. Each charge block is diagonal in its two temporal spin projections with opposite shifts, hence its determinant equals $(\prod_l u_l-1)^2$. A spatially homogeneous scalar deformation therefore gives a leading quadratic Pfaffian term proportional to

$$\left[s x\bar\varphi\,a\sum_l b_l/u_l+t x\bar\varphi\,a\sum_l c_l/u_l\right]^2.$$

The same conclusion holds for the original nonconstant spatial $\varphi$. Both left and right null spaces consist of spatially constant plane-wave sectors, so the first-order mass maps between them are unchanged when $\varphi$ is replaced by its spatial average. Eliminating the invertible complement between the right and left orthogonal decompositions shows that the leading degree-four Dirac determinant depends only on these maps. Taking its oriented analytic Pfaffian preserves the nonzero mixed coefficient of the displayed square, up to an overall nonzero constant. This argument requires no normality of the time-dependent matrix. Thus the globally centered numerator at the time-dependent unsplit field is nonzero, and the simple nearby zeros give the same second-moment obstruction. The condition $\bar\varphi\ne0$ remains in both conclusions. Fine lattices with a fixed positive physical gap contain the required unused layers.

## Replay

Run `python3 -I -B check_split_response.py` in this scratch directory. It differentiates the two-spin monodromy symbolically on both root branches and directly evaluates every unmarked-layer cofactor in the full time-recursion stencil at exact rational examples of temporal sizes 6 and 9. One free-layer pivot is varied to give rational crossing data in these finite fixtures. At a separate rational product-one unsplit stencil, the full two-spin charge has nullity two, the selected first cofactors vanish, and disjoint time profiles of zero mean give the exact mixed cofactor $-2/9999$ by direct principal minors. The upstream homogeneous root existence for actual compatible $N\ge36$ is analytic and is separately checked by its original finite fixtures at $N=36,39,45,48$.

From the research checkout, run `git show 08bc3c13:n1/research/openai_november_reproduction_20261201/majorana_elimination/check_negative_mass_zero_pair.py | python3 -I -B -`. The four rational bracket checks, magnetic/electric spin bounds, four center characters, and plaquette prices passed. Crossing proof Git blob `0f8bef2d2474c041f275ba415891fac5cad49fce`, upstream replay blob `b8a3e5fcfacfc364f316d6e5724cde4dcf8f097c`. The local exact checker SHA-256 is `8d74eca9c27b62a3b41791b27adf662097b84370b074c44a8a6f8827d6b70fc5`.
