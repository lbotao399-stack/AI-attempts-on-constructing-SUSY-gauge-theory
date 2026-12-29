# A quadratic tube for the original private plaquettes

## 1. Statement and source identification

Names in brackets refer to [the pinned evidence table](SOURCES.tsv). Use the selected massless SU(2) adjoint Majorana half-overlap with positive Berezin exponent, fixed orientation and smooth collar, trivial imposed center, zero angle, periodic links and spin antiperiodic on all four axes [Trajectory, Ordered, JV]. All inputs, including the fitted sequence, are used under their stated hypotheses. Keep $d,t$ fixed and take the cutoff sufficiently late. Constants can depend on them and on fixed word and derivative counts. Write
$$
 y=x_N,\quad M=a_0/a_N,\quad S_y=\exp((\log\log y)^2),\quad
 \tau=y^{-1/2}S_y,\quad \varepsilon=10^{-9},\quad B=\sqrt{\beta_{\rm bare}}.
$$
Here $B^2\asymp y$ and $\log M=O(y)$ [Passage, Probes]. Let $dU$ be probability product Haar measure and
$$
 \rho=\prod_p e^{(\beta_{\rm bare}/2)\operatorname{Tr}U_p}w(U_p),\qquad
 \mathcal Z=\int p_0\rho\,dU,\qquad
 d\nu_I=\mathcal Z^{-1}|T_I|\rho\,dU,\qquad m_I=\nu_I(1).
$$
$T_I=\langle\Omega_+,X_{i_1}\cdots X_{i_m}\Psi(U)\rangle$ uses $m$ prescribed original centered coordinates in order [Words, Correction]. Repeated sites and saturated ranks are allowed. For the differentiation bounds take a uniformly bounded finite linear combination with numerical coefficients constant along the differentiated link. Use the actual combined word in the mass $m_I$. A bounded Borel multiplier may be inserted after taking the absolute estimate at its supremum cost. Differentiating a varying coefficient requires its own derivative bounds.

The output monomial with no retained slots in [Retained] is exactly $T_I$. Its absolute value is bounded by the full Hilbert norm before the auxiliary integrations. Those kernels have probability mass one [Variation]. Hence [JV, (1)] gives
$$
 m_I\le C y^{m\varepsilon}\prod_{i\in I}d_i^{-(3/2-\varepsilon)},\qquad
 \nu_I(F_b)\le C y^{m\varepsilon}e^{-S_y^{3/2}}.                 \tag{1}
$$
Here $F_b$ is a prescribed flag at a site incident to a face of chord greater than $\tau$ [Sites, Startup]. We dropped the distances in the second estimate since each is at least one, also at coincidence. For row combinations sum the corresponding right sides. Odd words vanish. The two uses of (1) have respectively zero and one event probes. No derivative of an indicator enters the proof.

At a site use the two actual plaquettes in $(-1,-2),(-1,-3)$ of [Slice]. Write them as unit quaternions $(w_1,x),(w_2,z)$ with $x,z\in\mathbb R^3$. The common factor $B$ in the two color columns cancels in Gram–Schmidt. Define
$$
 r_0=|x|,\qquad r_1=|\operatorname{proj}_{z^\perp}x|,\qquad
 r_2=|\operatorname{proj}_{x^\perp}z|,\qquad
 \sigma=\frac{|x\times z|}{\sqrt{|x|^2+|z|^2}}.
$$
Use $\sigma=0$ at the origin and a fixed arbitrary two-plane when the held direction vanishes. Rank loss is product-Haar null by the private links [Slice]. These conventions agree almost everywhere for every $\nu_I$. Set inverse factors to zero at radius zero when integrating.

**Theorem.** For any fixed $D>0$ put $A_I=m_I+y^{-D}$. For one prescribed microscopic link and any fixed unit left derivative $X$, with $L_X=X\log\rho$ on the positive set and zero off it,
$$
 \mathcal Z^{-1}\!\int |X^j(\rho T_I)|\,dU\le C_D B^j A_I\quad (j=1,2),
 \qquad \int |L_X|^2\,d\nu_I\le C_D B^2 A_I .                 \tag{2}
$$
The second derivative estimate includes ordered pairs of directions on this same link. For $r=r_0,r_1,r_2,\sigma$, every $s>0$, and any measurable event $E$,
$$
 \nu_I\{Br\le s\}\le C_D A_I s^2,\qquad
 \int_{0<Br\le s}(Br)^{-1}d\nu_I\le C_D A_I s,\qquad
 \int_E(Br)^{-1}d\nu_I\le C_D\sqrt{A_I\nu_I(E)}.             \tag{3}
$$
For $0<p<2$ one also has $\int(Br)^{-p}d\nu_I\le C_{D,p} A_I$. The full unsmoothed frame has the weak first derivative described in §6. The theorem includes the vacuum $I=\varnothing$, $m_I=1$. The available public vacuum comparison [VacuumComparison] treats a six-coordinate density and specified scalar expectations. Here the input may be a signed microscopic insertion and the price keeps its actual absolute mass. We make no Gaussian comparison.

## 2. Local differentiation and exceptional faces

Use $\langle f\rangle=\mathcal Z^{-1}\int f\,dU$ even for functions already containing $\rho$. All links are integrated once. On the closed support, each face has chord at most $1/120$, the Wilson kernel satisfies $H_W^2\ge1/2$ and its norm is at most 13 [Gauge]. The flat spin seams on any of the four axes are central signs with trivial plaquette holonomy. They preserve the adjoint plaquette estimate and the local hopping norms. The open domain with chord less than $1/100$ has a uniform gap. For any one finite lattice one can cut off the smooth coefficient there by a smooth function equal to one near the closed support and zero outside this domain. None of the subsequent weighted estimates uses a derivative of this extension away from the support.

For each **fixed** $k\ge0$ the ordered derivatives of the cofactor at a single link satisfy
$$
 |X^k T_I|\le \sum_\alpha c_\alpha |T_{J_\alpha}|,\qquad
 |J_\alpha|\le m+2k,\quad c_\alpha\ge0,\quad \sum_\alpha c_\alpha\le C_{m,k}
                                                               \tag{4}
$$
on the support, with the same assertion for mixed directions. The right side uses fixed coordinates and common coefficients independent of the configuration. To see this, differentiate the finite even Grassmann exponential with the centered compensation held fixed. For each block $J$ of a partition of the ordered hits one inserts $\lambda^T C(\partial_J D)\lambda/2$ [Bonds, (3)]. The order in each block is inherited. In particular two hits give the differentiated quadratic and the product of two single-hit quadratics. In converting new letters to centered ones keep new-new and new-original contacts and omit the already compensated original-original block [Words, Bonds]. The contractions have bounded entries and equal-site support.

For repeated hits on one hop there are also higher hop derivatives. Each is bounded at fixed order and supported on the two endpoints. On the common gap contour a differentiated resolvent is a finite sum of strings $R H^{(b_1)}R\cdots H^{(b_l)}R$ with positive block sizes summing to the derivative order. This follows by differentiating $R=(\zeta-H_W)^{-1}$. The exterior resolvents have the uniform entry envelope $C e^{-c\,\mathrm{dist}}$ from [Bonds, §2], and each middle factor connects local endpoints. Thus the two external indices have a common summable envelope $C_k e^{-c(d(i,e)+d(j,e))}$. Periodic lattice balls have volume at most $C(1+R)^4$, uniformly in the side. Multiplication of the finitely many envelopes and the contact expansion give (4). We use none of the separated derivative gain in [Bonds, (2)]. In particular
$$
 \langle\rho |X^kT_I|\rangle\le C_{m,k}y^{(m+2k)\varepsilon}.      \tag{5}
$$

Call a link central if all incident faces belong to a fixed sufficiently small closed identity neighborhood, strictly inside a larger neighborhood on which $w\ge c>0$. There are at most six such faces at late cutoff. On the noncentral event a prescribed incident vertex is flagged for at least one of these faces. The next assertion applies to any fixed word $T_J$ and any fixed finite product $P$ of positive-order derivatives of $\log\rho$ at this link, including the empty product. At zeros, use the weighted expression extended by zero. For each $L>0$,
$$
 \langle\mathbf1_{\rm noncentral}\rho|T_J||P|\rangle=O_L(y^{-L}).   \tag{6}
$$
Indeed put $v_p=-\log w(U_p)$ on positive faces. The bump has $0\le w\le1$ and [Collar, (1)] gives $|\partial^b w|/w\le C_b(2b+v_p)^{2b}$, including reversed occurrences. Expanding derivatives of the logarithm therefore bounds $|P|$ by a fixed polynomial in $1+y+\max_{p\ni e}v_p$. If the maximum is at most $y^2$, use the finite union of (1) flag estimates. Since $S_y^{3/2}/\log y\to\infty$, all fixed powers are absorbed. Otherwise use an incident maximizer $p$ and absorb the **entire** polynomial into that one weight,
$$
 w_p(1+y+\max v)^C\le C' e^{-y^2/4}\sqrt{w_p}\,\mathbf1_{0<w_p\le e^{-y^2}} .
$$
Summing over possible maximizers upper bounds this quantity without any selector. The single-face positive replacement in [Probes, lines 192–248] for the same fixed coordinates, empty output and original denominator costs at most $C M^C$. The factor $e^{-y^2/4}$ absorbs this cost. This also handles simultaneous extreme faces without asking for a multi-face replacement. The weighted logarithmic products tend to zero at the boundary because the vanishing exponential dominates their fixed polynomial. For fixed cutoff they are integrable. Equations (4) and (6) allow any fixed number of cofactor derivatives in (6). On the central event all second log derivatives are $O(B^2)$, by the six Wilson traces and the smooth strictly positive local collar.

## 3. Two Haar integrations and the direct Sobolev estimate

This gives a short independent route with the price $y^{m\varepsilon}$. For a positive paired coefficient $H=P(A)$ of [Square], let $n=2|A|$ be its number of slots. At fixed original links this is a single signed ordered word with the indicated chirality signs, and $H\ge0$ on the support. Set $L=X\log\rho$, $M_X=X^2\log\rho$ there. By the preceding paragraph and smooth zero extension,
$$
 \langle H\rho L^2\rangle
 =\langle H X^2\rho\rangle-\langle H\rho M_X\rangle
 =\langle \rho X^2 H\rangle-\langle H\rho M_X\rangle .          \tag{7}
$$
Each equality uses the same denominator. The last one follows by twice differentiating Haar-invariant integrals of products or, equivalently, applying the divergence-free product rule twice. [Sprint03Haar](../XuGap/Sprint03Haar.lean) proves this operation from preservation of the measure and continuous derivatives along the motion. [Sprint03Fisher](../XuGap/Sprint03Fisher.lean) proves the weighted identity and a scaled Young inequality without any unweighted score integrability assumption.

By (5)–(6), $y^{4\varepsilon}\lesssim B^2$ and $y^{2\varepsilon}\lesssim B$, (7) costs $C B^2 y^{n\varepsilon}$. Cauchy under $H\rho\,dU/\mathcal Z$ gives $\langle H|X\rho|\rangle\le C B y^{n\varepsilon}$. The first derivative of $H\rho$ has the same absolute bound. No quotient by $H$ or $p_0$ occurs.

These budgets are integrated over the full product Haar measure. To apply paired_W11 on one link first, take as its exterior-dependent budget the sum of the slice mass, the absolute first-derivative integral divided by $B$, and the absolute second-derivative and curvature integrals divided by $B^2$. Integrate this budget over the exterior afterwards and divide once by $\mathcal Z$.

For the raw word, split rows by chirality. [Square, (1)] implies $|T_I|\le\sum_{A\subseteq I}\sqrt{P(A)P(I\setminus A)}$. Under each of the common weights $\rho|L|^j$ for $j=0,1,2$, Cauchy applied to the two factors gives $\langle |T_I|\rho |L|^j\rangle\le C B^j y^{m\varepsilon}$. Indeed the two paired lengths sum to $2m$. Apply the $j=1$ estimate also to the words on the right of (4) for $k=1$. The product rule now bounds $\langle|X^j(\rho T_I)|\rangle$ for $j=1,2$ by $C B^j y^{m\varepsilon}$. Polarizing the pure second derivatives and adding the Lie bracket, a bounded first derivative, gives ordered mixed derivatives. This already suffices for (3) with $A_I$ replaced by $y^{m\varepsilon}$.

A useful intermediate refinement uses a real component $T$ and $\psi_\eta(T)=\sqrt{T^2+\eta^2}-\eta$. Integration by parts once, $|\psi_\eta'|\le1$ and $0\le |T|-\psi_\eta(T)\le\eta$ give
$$
 \langle |T|\rho L^2\rangle
 \le \langle|XT|\,|X\rho|\rangle+\langle |T|\rho|M_X|\rangle .
$$
The error before taking $\eta\downarrow0$ is bounded by $\eta\langle |X^2\rho|\rangle$ at the fixed cutoff. [Sprint03RawScore](../XuGap/Sprint03RawScore.lean) proves this and the mixed product bound. Consequently a price $m_I+B^{-1}y^{(m+2)\varepsilon}$ suffices for the normalized score square. We next improve the additive remainder to any fixed power.

## 4. One-sided interpolation with the actual mass

Fix one constant left direction on the original link and write $U_h$ for the configuration translated by its exponential at time $h$. Only the chosen link moves. For $j,\ell\ge0$ with $j+\ell\le2$ we prove
$$
 \left\langle\rho\, |X^jT_I|\,|L|^\ell\right\rangle
 \le C_D B^{j+\ell}(m_I+y^{-D}).                              \tag{8}
$$
Choose an integer $k>2$ with $k(1/2-2\varepsilon)>D+m\varepsilon$. Its size is fixed before the cutoff grows. Equation (6) handles the noncentral part. Whenever $\rho(U)>0$ and the link is central, the arcs $|h|\le k/B$ stay in the larger positive neighborhood at each incident face for sufficiently large cutoff. Other faces are unchanged. Along this arc $|X^2\log\rho|\le C B^2$ uniformly, regardless of the exterior. Pick $\theta=+1$ for $L(U)\ge0$ and $-1$ otherwise. For $0<t\le k$,
$$
 \rho(U_{\theta t/B})\ge \rho(U)
       \exp\{t|L(U)|/B-Ct^2\},\qquad
 \rho(U)(|L(U)|/B)^\ell\le C_{k,\ell} t^{-\ell}\rho(U_{\theta t/B}).     \tag{9}
$$
The last inequality uses boundedness of $x^\ell e^{-x}$ for $x\ge0$.

Let $f(t)=T_I(U_{\theta t/B})$. Use the $k$ positive nodes $i=1,\ldots,k$ and real weights satisfying
$$
 \sum_i a_i i^p=j!\,\mathbf1_{p=j}\qquad (0\le p<k).
$$
The Vandermonde matrix is invertible. Taylor's formula at zero with integral remainder gives the exact equality
$$
 f^{(j)}(0)=\sum_i a_i f(i)-\int_0^k K(t) f^{(k)}(t)\,dt,\qquad
 K(t)=\frac1{(k-1)!}\sum_{i\ge t}a_i(i-t)^{k-1}.
$$
For $0<t\le1$ all nodes contribute. Binomial expansion leaves precisely $K(t)=(-t)^{k-1-j}/(k-1-j)!$. Elsewhere on $[1,k]$ the kernel is bounded. In particular $\int_0^k |K(t)|t^{-\ell}dt<\infty$ since $k>j+\ell$. Taking absolute values **before** this cancellation would lose integrability for $\ell\ge1$. The weights and near-end identity are [Sprint03Stencil](../XuGap/Sprint03Stencil.lean), `stencil` and `kernel_near_zero`.

Multiply by $\rho(U)(|L(U)|/B)^\ell$ and use (9) at each node and each positive remainder time. The left side is exactly the integrand of (8) divided by $B^{j+\ell}$. At fixed $t$, dominate the selected nonnegative translate by the sum of the two fixed translates. Each has the original integral by left invariance after dropping the central restriction. This is the content of `both_signs`. The field-dependent map itself need not preserve Haar. In the remainder $|f^{(k)}(t)|=B^{-k}|X^kT_I(U_{\theta t/B})|$. Tonelli, followed by (5), gives the upper bound
$$
 C_k\left(m_I+B^{-k} y^{(m+2k)\varepsilon}
                \int_0^k |K(t)|t^{-\ell}dt\right)\le C_{k,D}(m_I+y^{-D}).
$$
This proves (8). In particular no positivity or smooth phase of $T_I$ is needed. The product rule and (6) for the log Hessian give (2). For two constant left directions use
$2YX=(X+Y)^2-X^2-Y^2+[Y,X]$, with normalized directions as needed. A smooth tangential field at the private link is a bounded linear combination of three such fields if its speed is bounded. For an ordered second derivative one also needs bounded first derivatives of those coefficients along that link. Both bounds hold uniformly for the plane rotations of §5: the selected plaquette is obtained from its private link by fixed quaternion multiplications and possibly inversion, hence by an orthogonal map of $\mathbb R^4$. The conjugated plane generators have uniformly bounded matrices. In the orthonormal left tangent frame their coefficients are quadratic functions of the unit quaternion, with uniformly bounded first derivatives. The chosen exterior color axes stay fixed throughout each private-link differentiation.

## 5. A two-normal Haar estimate without conditional normalization

On a private-link slice hold the other links, including the other plaquette direction, fixed. Haar on that link pushes to Haar on the selected plaquette. Choose oriented orthonormal color axes such that $u,v$ measure the two projected components. Such axes can be chosen measurably, for example by projecting a least-aligned coordinate vector, breaking ties by index, then taking a cross product. For $r_0$ take any two axes. Write the quaternion as $(w,u,v,b)$, so $r^2=u^2+v^2$ or $u^2+v^2+b^2$. On the support $w\ge1/2$ by [Gauge]. For any real component $G$ of $\rho T_I$, define the two rotations
$$
 X:u'=w,\quad w'=-u,\quad v'=0,\qquad
 Y:v'=w,\quad w'=-v,\quad u'=0 .
$$
In quaternion notation they act by $q\mapsto a q a$ with $a=\cos(t/2)+i\sin(t/2)$ and its $j$-axis analogue. Probability Haar is preserved by both multiplications. [Sprint03Quaternion](../XuGap/Sprint03Quaternion.lean) and [Sprint03Private](../XuGap/Sprint03Private.lean) prove the action, compactness, normalized Haar law, and both derivative identities. The coordinates agree with $q_0 I-i\boldsymbol q\cdot\boldsymbol\sigma$ by the Pauli multiplication rule. The public matrix carrier [MatrixHaar] and this unit-quaternion carrier are identified here in ordinary mathematics.

First suppose $G\ge0$. At width $h>0$ use $F(t)=h\arctan(t/h)$ and $b_h(t)=F'(t)=1/(1+(t/h)^2)$. Set $D=XG$, $E=YG$, $K=YXG$ and $P=w^2D-3uwG$. Since $X(w^3G b_h(v))=w P b_h(v)$, integration against $XF(u)$ and then against $YF(v)$ gives
$$
 \begin{aligned}
 \int G w^4 b_h(u)b_h(v)
 &=-\int F(u)P\,YF(v)\\
 &=\int F(u)F(v)\,[w^2K-2vwD+3uvG-3uwE].
 \end{aligned}                                                    \tag{10}
$$
All integrals here are on one normalized Haar slice. Only $YXG$ occurs. The factor multiplying $G$ on the left is at least $1/64$ on $\{r\le h,G>0\}$. The right side has the factor $(\pi h/2)^2$ in absolute value. This proves the positive tube estimate [Sprint03Normal, Sprint03Tube].

For real signed $G$ apply (10) to $\psi_\eta(G)$ from §3. It is nonnegative, bounded by $|G|$, supported on the same cap and approximates $|G|$ uniformly with error at most $\eta$. Its slope has absolute value at most one and its second derivative is nonnegative. By one integration by parts
$$
 \int \psi_\eta''(G)(XG)^2=-\int\psi_\eta'(G)X^2G\le\int|X^2G|.
$$
The same holds for $Y$. Thus $\int|YX\psi_\eta(G)|$ is at most $\int (|YXG|+|X^2G|+|Y^2G|)$ by the product rule and $|ab|\le a^2+b^2$. Letting $\eta\downarrow0$ proves
$$
 \int_{r\le h}|G|\le 64(\pi/2)^2 h^2
 \int\big(|X^2G|+|Y^2G|+|YXG|+2|XG|+3|G|+3|YG|\big).             \tag{11}
$$
This step avoids differentiating the sign of the word [Sprint03Kato, Sprint03Signed]. For a complex coefficient add the two real-component bounds and use $|\Re T|+|\Im T|\le\sqrt2|T|$. Integrate the right side over the remaining product Haar factors, divide by $\mathcal Z$ only once, and apply (2) with the uniform change of directions described after (9). The result is $\nu_I(r\le h)\le C_D B^2 A_I h^2$. No bound on the conditional mass at a fixed exterior was invoked.

For nonzero $x,z$ one has
$$
 \sigma\le \min(r_1,r_2)\le\sqrt2\,\sigma .
$$
Indeed the two denominators for $|x\times z|$ are respectively $|z|,|x|$. The exceptional zero sets are null. The union of the two small tubes therefore suffices for $\sigma$. On the shell $2^{-n-1}s<Br\le 2^{-n}s$, the inverse is at most $2^{n+1}/s$. Multiplying by the tube bound and summing gives at most $4 C_D A_I s$. The same geometric series with power $p$ converges exactly for $p<2$ in this calculation, and the part $Br>1$ costs at most $m_I$. For an event split at $s$ to obtain
$$
 \int_E(Br)^{-1}d\nu_I\le4C_D A_I s+\nu_I(E)/s .
$$
Use $s=\sqrt{\nu_I(E)/A_I}$ for positive event mass and take $s\downarrow0$ for zero mass. This proves (3). [Sprint03Inverse](../XuGap/Sprint03Inverse.lean) proves actual integrability along with the dyadic bound. [Sprint03Marked](../XuGap/Sprint03Marked.lean) proves the two-event union, the transition bound and the restricted inverse inequality. These are estimates in the original unnormalized marked measure.

## 6. Weak derivative of the unsmoothed original frame

Let $e=x/|x|$, $b=z-(e\cdot z)e$, $f=b/|b|$, and use the frame $(e,f,e\times f)$ with the transpose convention of [Slice]. Along a unit derivative $Z$ of **any** of the seven stencil links, the speeds $|Zx|,|Zz|$ are bounded even if both plaquettes move. On the full-rank set
$$
 |Ze|\le C/|x|,\qquad
 |Zf|\le C(1+|z|/|x|)/r_2\le C(1/r_2+1/r_1).
$$
The second bound uses $|x|r_2=|z|r_1$ and differentiation of the normalization map. The normal has the same combined bound, so $|ZR|\le C/\sigma$. This reasoning conditions on a private link only **after** computing the genuine stencil derivative.

Away from rank loss $|Z\sigma|\le C$: the derivative of $|x\times z|$ costs at most $C(|x|+|z|)$, the derivative of the denominator is bounded and the numerator is at most half the squared denominator. Take a smooth cutoff $\chi(\sigma/\delta)$ which vanishes through one and is one from two on. The product $\chi(\sigma/\delta)R$, extended by zero near rank loss, is a smooth matrix-valued function on the entire group at each fixed $\delta>0$. It agrees with the original frame wherever $\sigma\ge2\delta$. Under $\nu_I$ the error from differentiating the cutoff is at most
$$
 C\delta^{-1}\nu_I(\sigma\le2\delta)\le C_D B^2 A_I\delta .
$$
The omitted regular derivative has the same bound by (3). For $\delta=s/B$ the cost after division by $B$ is $O_D(A_I s)$.

At each cutoff the bare frame is also $W^{1,1}$ under product Haar. For this unweighted statement one cannot assume the collar cap in (11). In fixed two-plane coordinates Haar on the sphere has bounded projected density near zero: parameterize by $(u,v,\sqrt{1-u^2-v^2}\cos\phi,\sqrt{1-u^2-v^2}\sin\phi)$. The area element is $du\,dv\,d\phi$ since the normal-coordinate metric block has determinant $1/(1-u^2-v^2)$ and the angular coefficient cancels it. The same private-link union and cutoff argument then costs $O(\delta)$ with a finite derivative integral. This proves the weak derivative by testing the smooth cutoffs and passing to the limit. It also proves for the original weighted word, by the product rule and (2)–(3),
$$
 \mathcal Z^{-1}\|Z(\rho T_I R)\|_{L^1(dU)}\le C_D B A_I,\qquad
 \int_E |ZR|\,d\nu_I\le C_D B\sqrt{A_I\nu_I(E)}.                 \tag{12}
$$
Consequently the ordinary Haar integration by parts against a smooth test is valid with this literal rank-zero extension, without an extra measure supported on rank loss. No second weak derivative of the frame is claimed.

## 7. Application to one repeated-color scalar term

The following estimate uses only a particular fixed row. In [Physical, lines 221–246] and [Deletions, lines 62–70] the derivative is the sum of the two transported derivatives at $o$ in color $a$, **and the output slot is $(o,a)$** with a prescribed spin. In [FE, (4)] the linear stencil gives the term $-(\dot D^a X)_l\partial_l\mathsf P^a$. Extracting the coefficient of a linear shift $\kappa$ in just this term gives, up to the displayed common sign and prefactors,
$$
 C_o=\sum_a(\dot D^a\kappa)_l\partial_l\mathsf P^a .
$$
Keep the actual finite spin weights in the constants. The estimate applies to any bounded input column with $\sup_j|\kappa_j|\le K_\kappa$ coefficientwise. In particular one may keep $K_\kappa=a_N^{3/2}Q_\kappa(y)$ for an equation column with that normalization [JointLocal, Readings]. It includes bounded Borel frame coefficients without differentiating them. Let $I$ consist of the four remaining fixed centered slots of two bilinears [Bilinear, (1)]. For any of the preceding frame radii, on the same gauge field,
$$
 \int |C_o|\,[1+(Br)^{-1}]\,d\nu_I
 \le C K_\kappa\,y^{4\varepsilon}\,\tau .                         \tag{13}
$$
The inverse-weight version is a stability estimate on the scalar kernel. It does not identify this kernel with the separately differentiated column in a Ward equation.

To prove (13), take $R=\lceil y^{1/32}\rceil$ as in [Bonds]. Use a box of radius $5R$ containing both hops, increasing its radius by two if needed. If some flag occurs, (4)'s resolvent envelope gives $|C_o|\le C K_\kappa$ without any contraction gain. The union bound in (1) gives mass at most $C R^4 y^{4\varepsilon}\exp(-S_y^{3/2})$. Apply (3) to that same event, with $D=1$. The price of the inverse part is at most $C K_\kappa R^2 y^{4\varepsilon}\exp(-S_y^{3/2}/2)$. Both bad-box prices are absorbed in (13).

On a good box, lift the spin signs to the complement of the box, which is possible since its radius is smaller than the period divided by ten, and fix an ordered coordinate tree gauge at the evaluation field, rooted at $o$. The change of basis is held fixed while computing the hit. For a hop starting at distance $l\le 3R$ from $o$ the transformed link differs from identity by at most $C(1+l)^2\tau$. Indeed the two tree paths to its ends and the hop can be reduced by sorting their coordinate steps and cancelling backtracks. There are at most $C(1+l)^2$ adjacent transpositions. Each inserts one conjugated plaquette inside distance $l+1$ and the norm of a product minus identity is bounded by the sum of the unitary factor errors. The transported direction at the backward hop consequently differs from the root direction by $O(\tau)$. These estimates apply in the adjoint representation with a fixed factor.

Compare with the flat operator with the same spin character in this fixed basis. The comparison may be carried out on the finite torus by extending the chosen vertex gauge arbitrarily off the box. In a contour resolvent difference $R_U-R_0=R_U(H_U-H_0)R_0$ the sum of absolute endpoint errors incident to a local hit is bounded by
$$
 C\sum_{l\le 3R}(1+l)^4 e^{-c l}(1+l)^2\tau + C e^{-c'R}
 \le C'\tau .
$$
Indeed one resolvent runs from a fixed hop endpoint to the changed hop and the other has a uniformly summable free endpoint. Exterior hops have bounded difference and an exponential tail. Apply this estimate to each of the two resolvents in the differentiated contour and use the $O(\tau)$ difference of the differentiated local hops [Bonds, lines 218–240], [Force, lines 322–340]. Retaining $l$ inside the summable kernel is what removes the $R^2$ loss in a uniform box estimate.

At the flat field each free resolvent is color identity tensored with a site-spin matrix. Each differentiated hop has a single color factor $\pm\operatorname{ad} T_a$. Its row $a$ vanishes because $\langle T_a,[T_a,T_b]\rangle=0$ for every $b$. Hence the free endpoint contraction vanishes **for the original bounded column**, with no need to assign it a flat limit. Only the row error remains, giving $|C_o|\le C K_\kappa\tau$. The good-box contribution follows by (1) and (3), proving (13). For this repeated-color contraction with the four remaining coordinates fixed, the gain relative to $K_\kappa y^{4\varepsilon}$ is $O_\gamma(y^{-\gamma})$ for every $\gamma<1/2$. The comparison holds the input column fixed at the evaluation field and requires no derivative of that column.

This estimate keeps the two spectator sites fixed, including coincidence, and excludes any sum over distant sites. In a physical sum one must restore the two factors $a_N B_N(v)$, the root profile, all equation and test normalizations, and all other signed terms. The estimate cannot by itself yield an engineering gain in $a_N$ for the complete zero jet. In particular it gives no color vanishing for the separate shift of a differentiated frame.

## 8. Verification boundary

The precise source contract is [Map, Hierarchy, JV]. The proof pays for local derivatives of the microscopic empty-output word, the inverse singularity of the original spatial frame and the stated one-row consequence. A bounded whole-history observation may multiply the final absolute inequality by its supremum if the auxiliary draws still integrate to one. Differentiating that observation, an output-bearing coefficient or the likelihood of the auxiliary draws requires extra input. [JV, lines 436–463] expressly separates those likelihood derivatives. [Ward, lines 425–446] describes the broader physical list. Neither a growing number of original slots, the signed sum of all physical contact terms, nor a bound uniform in $t,d$ is inferred.

The Lean modules prove the measure, calculus, algebraic interpolation and concrete quaternion statements itemized in [README.md](README.md). The application of the cited RG results, the contour and collar estimates, Taylor remainder integration, change of color axes on each exterior, exterior averaging, frame differentiation and the repeated-color application above are mathematical arguments in this note. The limits and the physical sources in those arguments have not been encoded as a Lean construction of the lattice theory.
