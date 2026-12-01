# An incident electric rotation and a magnetic plaquette in the physical current

Issue 149, B08.3. Use the two masses, original Ward columns and Gram normalization of the [physical Casimir law](positive_current_electric_casimir.md). Take $u=N/3$ or either neighbor. On either adjacent long-arc slab at $N/3$, or the centered long-arc slab at the neighbors, let $X$ contain any subset of the three outgoing spatial bonds at one vertex. Orient its temporal plaquettes with the spatial bond first and use the genuine Wilson kernel $k_\beta(W)=\exp[\beta(\operatorname{tr}_{\mathbf2}W/2-1)]$. On the selected bonds replace $k_\beta(W_e)$ by $k_\beta(R_e W_e)$ with $R_e=\exp(i\theta_e\cdot\sigma/\sqrt\beta)$ for fixed real color vectors $\theta_e$, averaging their simultaneous conjugation with probability Haar measure. On either endpoint spatial slice multiply by a bounded continuous color-invariant real test $f$ of finitely many spatial clover leaves $\sqrt\beta\,v_P$ transported on fixed paths to their common root. The unit-quaternion convention is $U=qI-i\sigma_j v^j$. The two roots may be at any fixed relative offset.

In each original matrix readout the integrated mark, conjugated by $G_\sigma(u)^{-1/2}$ on both sides, converges in operator norm to the identity times
$$
 \mathbb E\!\left[
   f(G_{\rm spatial})\int_{SU(2)}
   \exp\!\left(-\tfrac12\sum_{e\in X\;\rm bonds}|\theta_e|^2+
        \sum_{e\in X\;\rm bonds}(\operatorname{Ad}_h\theta_e)\cdot G_e\right)\,dh
 \right].                                                               \tag{1}
$$
Here $G$ is the three-color Gaussian lattice curl with one-color covariance the exact-curl projection. Both the spatial and temporal entries use their actual basepoints and chosen plaquette orientations at the specified endpoint. Reflecting the construction switches endpoints and reverses temporal faces. The star average fixes the independent color convention between the two roots. In particular $f=1$ gives the full characteristic $\exp[-\tfrac12\sum_{e,f\in X\;\rm bonds}(I-C_X)_{ef}\theta_e\cdot\theta_f]$ of the electric generators $2J/\sqrt\beta$ on that star, with $C_X$ the temporal covariance in the [Fourier calculation](positive_current_electric_casimir.md). This quantum characteristic includes arbitrary triples of test vectors.

**Real and imaginary source parts.** Let $V$ be the Haar-averaged product of the translations by $R_e$ in the positive electric representation, using the convention of the [vacuum star](../signed_window/signed_electric_color_rotation.md). It is a contraction and commutes with the original electric convolution $K$, any bondwise change of stiffness and every dimension projection. Inserting the Hermitian contraction $(V+V^*)/2$ on a disjoint spatial mask gives a deformed vacuum pressure per site bounded above by the mask density times its stated Gaussian mean times the real deformation parameter $v$, plus $O(v^2)+o(1)$. Equation (4) of the [current comparison](positive_current_electric_casimir.md) and the two signs of $v$ give the same local mean in every centered current. For $(V-V^*)/(2i)$ the Euclidean kernel ratio is purely imaginary $ih_\beta$ with $h_\beta$ real. The majorant $|1+ivh_\beta|\le 1+v^2h_\beta^2$ has zero linear coefficient. The two shifted kernels in $h_\beta$ cost at most $C_{\theta,a}\exp[a\sum_{e\in X}Y_e]$ at any fixed $a>0$, where $Y_e=\beta(1-q_e)$. The same Gaussian block estimate and the same Pfaffian comparison on this majorant give upper pressure $O_\theta(v^2)+o(1)$. For the fixed positive mass the absolutely convergent massive hopping series on the gauge probability weighted by the positive majorant gives the cancellation proved after (5) in the current comparison. The resulting imaginary part tends to zero, including in complex plane directions. The centered limits for the bounded $V$ pass to the positive integer-cut polar column and both mixed adjacent pairings by the unit-lag norm estimate there.

**A bounded approximation to the joint source.** First let $f$ be bounded by one and Lipschitz, and denote its spatial multiplication by $O$. Work at the early endpoint. Use the [incident-slab convolution](../signed_window/signed_incident_electric_magnetic.md) on the finite set $S$ of its spatial links and paths. It gives $\|O_L-O\|\le C_f/A$ at representation width $L=\lceil A\sqrt\beta\rceil$. Reduce the stiffness to $\alpha\beta$ on $S$ only, with $\alpha<1$ sufficiently close to one, and write the new product as $K_\alpha$. The same neighboring-dimension bound gives a uniform operator norm at fixed $A,\alpha$ for the relative kernel of $O_L V K_\alpha$ and its adjoint between two original $K^{1/2}$ factors. Indeed $K^{-1/2}O_L K_\alpha^{1/2}$ is bounded by the cited bin estimate and $V$ commutes with $K_\alpha,K$ and all the bin cuts. Both its Hermitian parts consequently admit the two signed mask perturbations of (4).

For the Hermitian part the Euclidean kernel is the half sum of the ordered early-endpoint mark with $R_e$ and its reflected late-endpoint mark with all $R_e^{-1}$. The [finite mixed-source pressure estimate](../signed_window/signed_incident_electric_magnetic.md) applies separately to both by the same positive Gaussian envelope. In its formula for $h_{\rm G}$ keep the early rotation and the inverse late rotation, in the two respective terms. Each logarithm has the same uniform replacement by the Gaussian linear function there and the same absolute envelope as its inverse. The reflected Gaussian means agree since time reflection interchanges the endpoint spatial leaves and reverses all the temporal leaves. Thus the mask upper slope is the early Gaussian mean with the extra tilt $\exp[(1-\alpha)\sum_{e\in S}|G_e|^2/2]$, with the rotation log on $S$ multiplied by $\alpha$, up to $C_{f,\theta}/A$. For the other Hermitian part the Euclidean kernel is purely imaginary, with the half difference of these real coordinate kernels. Its $1+v^2h_\beta^2$ majorant again has zero slope. The fixed-mass hopping comparison works on both majorants since for small enough $1-\alpha$ their absolute envelopes square to at most $C\exp[a\beta E]$ per disjoint support for small fixed $a$. All bounds here retain the unmarked denominator and the Gaussian pressure estimate's disjoint supports. Applying (4), log secants and translation to the bounded relative kernels puts the projected current expectations within $C_{f,\theta}/A+o(1)$ of the indicated Gaussian mean at fixed $A,\alpha$. At $u=N/3$ this first applies to either neighboring diagonal, and the bounded relative kernels transfer to both adjacent mixed pairings using the same unit-displacement norm estimate.

**Removing both approximations with the currents present.** In the original potential cut $T=A_0 K A_0$, denote the kinetic polar isometry by $U$, and write $\widetilde B=U^*BU$ for an electric operator $B$. For the approximations just made $B$ will be $V K_\alpha K^{-1}$ or $V(K_\alpha K^{-1}-I)$. For the early spatial placement the ordered pairing between source directions $v,w$ has the exact interior factors
$$
 T^c O T^{1/2}\widetilde B T^d,qquad c+d+1/2=b=N-u-2 ,
$$
where $c$ is a nonnegative integer, $d$ a positive half-integer and both are $b/2+O(1)$. This follows since $A_0$ commutes with spatial gauge multiplication and $K^{1/2}A_0=U T^{1/2}$. The remaining short-arc length is $a=u-2$. Put $s_L=N-2-2c$, $s_R=N-2-2d$, so $s_L+s_R=2u+1$. In the original spin sum and normalization $1/(N^3Z_0)$ use
$$
 \begin{split}
 F(r)&=\sum_{\rm spin\ outputs}\operatorname{Tr}
    [T^{s_L-2-r} T_v T^c O T^r O^* T^c T_v^*]/(N^3Z_0),\\
 H(r)&=\sum_{\rm spin\ outputs}\operatorname{Tr}
    [T^{s_R-2-r} T_w T^d\widetilde B^*T^r\widetilde B T^d T_w^*]/(N^3Z_0).
 \end{split}
$$
Cauchy–Schwarz in the Hilbert–Schmidt pairing bounds the original ordered form by $[F(1/2)H(1/2)]^{1/2}$. The middle powers are split as $T^{1/4}T^{1/4}$. The two outside short half-lengths in the two norms add to $a$, by the identity for $s_L+s_R$. Each diagonal function is log convex in $r$ by its positive transfer-ratio expansion and counts exactly $N$ steps. At zero,
$$
 F(0)=p_v(s_L)\mathbb E_{\rm spatial,v}|O|^2,\qquad
 H(0)=p_w(s_R)\mathbb E_{\rm electric,w}B^*B,
 \qquad p_v(s)=v^*G_\sigma(s)v.
$$
The first measure is the actual central potential slice and the second the actual central electric slab at the indicated lags. At $R=\lfloor N/7\rfloor$ the spatial marks in $F(R)$ are ordinary bounded multiplications. Each of the two separated electric marks in $H(R)$ is a full physical Wilson slab with at most a fixed number of temporal faces weighted by the shifted and stiffness-changed kernels, or their difference. Their raw gauge multipliers have absolute value at most $e^{C_{S,\theta}\beta}$, uniformly for $\alpha$ near one. These two slabs are separated by $R-1$ unchanged steps. The positive-mass sheet bound and the negative-subpole comass bound used in the [static strip](current_static_strip.md) therefore imply
$$
 R^{-1}\log[F(R)/p_v(s_L)]\le M+o(1),\qquad
 R^{-1}\log[H(R)/p_w(s_R)]\le M+o(1)
$$
for $\|O\|$ bounded uniformly. Here $M=\log(2593/2592)$ at fixed mass and zero on the negative strip. An identically zero endpoint already gives zero at the interior. Log convexity at $r=1/2$ and the physical unit-lag bounds now give
$$
 \frac{|\text{ordered pairing}|}{\sqrt{p_v(u)p_w(u)}}
 \le (1+o(1))\big[
       (\mathbb E_{\rm spatial,v}|O|^2)(\mathbb E_{\rm electric,w}B^*B)
                \big]^{(1-1/(2R))/2}.                                  \tag{2}
$$
Indeed the two endpoint factors multiply to $e^{M/2+o(1)}$, whereas $[p_v(s_L)p_w(s_R)/(p_v(u)p_w(u))]^{1/2}=e^{-M/2+o(1)}$. Adjunction gives the late placement and allows independently chosen test directions.

For $O_L-O$ the spatial expectation in (2) is at most $C_f^2/A^2$, and $V K_\alpha K^{-1}$ is uniformly bounded for $\alpha$ near one. For $B=V(K_\alpha K^{-1}-I)$ its squared electric norm tends to zero as $\alpha\uparrow1$ after refinement: the relative ratio is uniformly bounded and, on bounded $d_e/\sqrt\beta$, converges uniformly to $\prod_{e\in S}\alpha^{-3/2}\exp[-(1-\alpha)d_e^2/(2\alpha\beta)]$. Use the genuine current dimension tightness and then let $\alpha\uparrow1$. The Gaussian envelope permits the same limit on its side. Sending $A$ to infinity proves (1) for bounded Lipschitz tests.

For bounded continuous $f$ use approximation in squared norm under the finite spatial Maxwell law at the potential cut in $F(0)$. That current law follows from the [spatial pressure source](../signed_window/signed_spatial_curvature_law.md): take a disjoint spatial mask of the bounded multiplication and a small real multiple of it in the log partition. In the rectangular comparison group the neutral middle factor as $T^{1/2}D T^{1/2}$ with positive mask multiplier $D$, for a cutoff leaving half a neutral step on each side. Its Schatten-$N$ norm is determined by its $N$th trace power, equal to that with $D^{1/2}T D^{1/2}$; the rest of (4) is unchanged. The same pure pressure slope and massive hopping argument give the Maxwell means of bounded Lipschitz tests and hence spatial finite-family weak convergence, uniformly for the current direction. Apply this also to the bounded continuous squared approximation errors by weak convergence. On the Gaussian side Cauchy–Schwarz applies because the finite rotation exponential has finite second moment. This completes the removal for (1).

For one spatial $12$ and one temporal $01$ face incident at the same root, take $f=e^{-s\beta|v_{12}|^2/2}$, $s>0$. The modulus $c$ of their one-color curl covariance obeys $c\ge1/16$ by the [shared-link integral](../signed_window/signed_incident_electric_magnetic.md). Relative to the unmarked current, the connected scalar limit for $\theta\ne0$ is exactly
$$
 (1+s/2)^{-3/2} e^{-|\theta|^2/4}
 \left[\exp\!\left(-\frac{s c^2|\theta|^2}{2(1+s/2)}\right)-1\right]<0.
$$
It is a local electric–magnetic correlation with both original separated current sources present.

[Exact replay of 16 noncommuting half-step allocations](check_current_incident_cuts.py)

**The common color frame and the oriented local coefficient.** Take the spatial positive $12$ leaf based at the early endpoint of the spatial-first positive $10$ temporal face at the same vertex. With its spatial and temporal imaginary quaternion vectors in that one common gauge frame, set $B=\sqrt\beta\,v_{12}$ and $E=\sqrt\beta\,v_{10}$. In relative matrix operator norm the actual insertion gives
$$
  G_\sigma(u)^{-1/2}G_{\sigma,B\cdot E}(u)G_\sigma(u)^{-1/2}
     \longrightarrow 3c I,\qquad
 c=\int_{[-\pi,\pi]^4}
     \frac{(1-\cos p_2)(1-\cos p_0)}
          {2\sum_{\mu\;\rm axes}(1-\cos p_\mu)}
             \frac{d^4p}{(2\pi)^4}\ge\frac1{16}.                       \tag{3}
$$
The numerator and denominator use the normalization of the original Wilson leaves. This is an oriented elementary-face insertion between the original clover sources. The long-arc comparison retains every source leaf. Formula (3) uses the early spatial leaf. The reflected construction reverses the temporal orientation. Holding fixed its oriented curl and moving only the spatial face to the far endpoint instead adds the temporal Fourier phase and reverses $c$ at these offsets.

For $s>0$ take the bounded charged spatial multiplication $O^j=B^j e^{-s|B|^2/2}$, where $j$ is a color component in an orthonormal spin-one frame. Replace the independent average on the electric star by the vector of electric translations
$$
 V^j(\theta)=\int_{S^2} n^j V(\exp(i\theta n\cdot\sigma/\sqrt\beta))\,dn ,
$$
with $dn$ probability area measure and $V(R)$ left translation on this bond. Both columns intertwine the neutral physical space with the invariant space carrying one external adjoint at the common root. The endpoint gauge rotation acts on their three components by the same real orthogonal matrix, and their contraction gives the gauge-invariant, **jointly rotated** mark. Its coordinate expression is the average over $n$ of $(n\cdot B)e^{-s|B|^2/2} k_\beta(R_n W_{10})/k_\beta(W_{10})$. All three components of $V$ have operator norm at most one. This construction retains the relative color between $B$ and $E$.

Apply the bounded spatial convolution componentwise, which preserves its adjoint transformation law. The same relative-bin estimate for its three components and the same root-fixed Gaussian box bound apply to the invariant contracted kernel. Both Hermitian parts are estimated on gauge-invariant disjoint masks exactly as above. In the Gaussian small-link chart both factors at each root now receive the same color rotation. Their contraction has the indicated common-$n$ Gaussian mean. No independent rotation is averaged between the two entries. For removing the approximation replace the middle $T^r$ in both $F(r)$ and $H(r)$ of (2) by $T_{\rm adj}^r$, the original kinematic transfer tensored with the identity on the external adjoint and restricted to its invariant space. Write the first spatial factor in $F$ as $O^*$ and the second as $O$ for this neutral-to-charged convention. The kinetic intertwiner is $U_{\rm adj}^* V U$, where $U_{\rm adj}$ is the kinetic polar isometry on the same charged space. The square-root and Cauchy–Schwarz algebra then holds with identical half-lengths. At zero the two diagonals use the charged column norms $O^*O$ and $V^*V$. At the integer endpoint $R$ the static adjoint color is transported by the unitary temporal Wilson line between the two marks, by the [charged transfer construction](current_static_strip.md). This adds at most a fixed color factor in the Euclidean absolute integral. The same endpoint and log-convex estimates prove (2) for the charged columns. This removes both approximations with all fields in their original vacuum.

For the common color axis the limiting marked scalar is
$$
 c\theta(1+s/2)^{-5/2}
   \exp\!\left[-\theta^2/4-
                   s c^2\theta^2/(2(1+s/2))\right].                     \tag{4}
$$
Indeed for each $n$ the exponential tilt by $\theta n\cdot G_{10}$ shifts $G_{12}$ to mean $c\theta n$ with covariance $I/2$. Completing its square with $e^{-s|G_{12}|^2/2}$ multiplies the mean by $(1+s/2)^{-1}$, yields the determinant $(1+s/2)^{-3/2}$, and produces the stated exponential. The Fourier rows for the $12$ and $10$ faces are $D_1 A_2-D_2 A_1$ and $D_1 A_0-D_0 A_1$. Their overlap is $D_2\overline D_0$, whose parity-even part gives (3). The denominator is at most sixteen and the normalized numerator integral is one.

To take the derivative at $\theta=0$ in the current, $V^j(0)=0$ and the charged norm error of $V(\theta)/\theta-V'(0)$ acting on the centered electric column is at most $C |\theta|[\mathbb E(d_e/\sqrt\beta)^4]^{1/2}$. This follows from $|e^{ix}-1-ix|\le x^2/2$ on each generator eigenspace and $\|2n\cdot J\|\le d_e$ on spin $(d_e-1)/2$. The fourth moments are uniform. At the separated integer endpoint the differentiated coordinate kernel is just the original Wilson kernel times $n\cdot E$, bounded by $\sqrt\beta$ in absolute value. Hence the same two-time estimate (2) applies to this difference, first at fixed nonzero $\theta$ and then as $\theta\to0$. The spatial unit-vector integral gives $\int n^j n^k\,dn=\delta_{jk}/3$ in this orthonormal color frame. Differentiating (4) therefore gives $3c(1+s/2)^{-5/2}$ for the true insertion $e^{-s|B|^2/2} B\cdot E$.

Finally $|B|^2\le2Y$, $Y=\beta(1-q_{12})$. At the actual potential cut $s_L$ in (2), the one-spatial-orientation deformation by $1+\eta$ inserts $\exp[-\eta\sum Y]$ over that sheet in its positive spatial probability. Its rectangular pressure bound is $-3\eta/4+C\eta^2+o(1)$ per spatial site by the same one-plane comparison, now with a spatial rather than temporal potential. Jensen, translation and both signs give $\mathbb E Y\to3/4$. The spatial weak law above gives $|B|^2$ limiting mean $3/2$. Consequently its true mean also tends to $3/2$, by truncation for the lower bound and $2\mathbb E Y$ for the upper bound. Thus $|B|^2$ is uniformly integrable in these physical slice states. In (2) take $O^j=B^j(1-e^{-s|B|^2/2})$, $V=V'(0)$. The squared spatial expectation goes to zero on taking the large-$N$ limsup then $s\downarrow0$. The squared electric expectation is bounded by the physical second moment. The possible $\sqrt\beta$ spatial norm in the endpoint bound changes its log by $O(\log\beta)=o(R)$. This proves (3) in both mass regimes and for either physical adjacent slab with its own early spatial endpoint.

**An arbitrary shared spatial color frame.** In (1), take any bounded continuous function $f$ of the finite family of spatial leaf vectors transported to the star root, with its components in the same frame as the test vectors. In the physical insertion average $f(\operatorname{Ad}_{h^{-1}}\sqrt\beta\,v_{\rm spatial})$ and the rotation by $hR_e h^{-1}$ over the **same** $h$. Then (1) holds with $f(G_{\rm spatial})$ inside the integral replaced by $f(\operatorname{Ad}_{h^{-1}}G_{\rm spatial})$. Global color invariance of the joint Gaussian makes this common integral equal to
$$
 \mathbb E\!\left[f(G_{\rm spatial})
     \exp\!\left(-\tfrac12\sum_{e\in X\;\rm bonds}|\theta_e|^2+
               \sum_{e\in X\;\rm bonds}\theta_e\cdot G_e\right)\right].
$$
For a complex test use real and imaginary parts. The source and sink retain their full zero-spatial-momentum sums.

Use the external Hilbert space $L^2(SU(2),dh)$ at the root, with its unitary left-regular representation. The spatial column at $h$ multiplies by $f(\operatorname{Ad}_{h^{-1}}\sqrt\beta\,v_{\rm spatial})$ and the electric column translates by the conjugated star rotations. Under a root gauge rotation $g$, changing $h$ to $gh$ intertwines these columns with the neutral physical inputs. Their bounds are $\|O\|\le\|f\|_\infty$, $\|V\|\le1$ by probability Haar. For Lipschitz $f$, the componentwise spatial convolution and the dimension-bin bound are uniform in $h$; Cauchy–Schwarz under $dh$ gives the same kernel operator bound as before. In the coordinate representation the early and reflected kernels now each integrate a single shared frame. Their localized Gaussian replacements use the same fixed paths and chart, with all error and majorant bounds uniform in $h$. The signed mask argument consequently computes their Gaussian mean in this common frame.

In (2) the middle transfer is the restriction of the bounded kinematic transfer tensored with this unitary spectator's identity to its gauge-invariant subspace. Each spectral moment is obtained from a Hilbert–Schmidt map **out of the neutral input**, with the output norm integrated over $h$. Specifically the squared norm of the unmarked neutral column is finite, and $O,V$ are bounded into the external Hilbert space. Positivity and the spectral theorem give the same ratio interpolation; no trace over an identity on the spectator is used. At the integer endpoint the Wilson line pulls back $h$ by a Haar-preserving translation. The $dh$ integral of the transported product is bounded by the same coordinate envelopes on the two original marks. These facts prove (2) and the two approximation bounds also with the shared frame. For bounded continuous $f$, the squared spatial approximation error is its **Haar-averaged** square, a bounded continuous color-invariant spatial test covered by the previous spatial limit. This proves the general statement.

For comparison, if the full centered spatial $12$ clover replaces the single positive $12$ leaf of (3), the coefficient of that same centered spatial contraction with one positive $10$ leaf vanishes. All four spatial leaves are transported to the same root. In the limiting Gaussian each forward spatial face has its actual basepoint $x-\gamma\hat1-\delta\hat2$, $\gamma,\delta\in\{0,1\}$, with the orientation $12$ in the centered sum. The positive $10$ face stays at $x$. The scalar Fourier factor from this sum is
$$
 \tfrac14(1+e^{-ip_1})(1+e^{-ip_2})D_2\overline D_0.
$$
Since $(1+e^{-ip_2})D_2=2i\sin p_2$ and the denominator in (3) is even in $p_2$, its integral vanishes. Each transported leaf obeys the same squared-norm uniform integrability because conjugation preserves the norm. The charged derivative and unclipping argument therefore applies to each of the four leaves before taking the centered sum. This identifies the cancellation in this particular current-interior magnetic clover insertion.
