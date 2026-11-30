# A fixed transfer-energy band for the complete electric–magnetic current

Use the original thermal Wilson–Majorana transfer with $V=N^3$, $g^2=K/\log N$, $\beta=4/g^2$, fixed $K>0$, and $|m|\le1/2592$. Let $Q_\alpha(\boldsymbol p)$ be the unnormalized spatial Fourier sum of the complete ordered current in output $\alpha$ and an arbitrary complex unit electric–magnetic direction $(a,b)$. Let $w_i=\lambda_i^N/\operatorname{Tr}_{\rm phys}T^N$ for the physical transfer eigenvalues $\lambda_i$. There exist $A>1$ and $c>0$ independent of the mass, spatial momentum and source direction such that for all sufficiently large $N$,
$$
 \frac1V\sum_{\substack{\alpha,i,j\;\mathrm{outputs\ and\ physical\ states}\\
                   A^{-1}\le\lambda_i/\lambda_j\le A}}
     (w_i+w_j)|(Q_\alpha(\boldsymbol p))_{ij}|^2\ \ge c g^2.          \tag{1}
$$
The two lower outputs in the temporal transfer basis already suffice. In the four-output Gram $G(t,\boldsymbol p)$ the first mark is reflected in the original scalar product. At separated times and $\boldsymbol p=0$, (1) gives
$$
 \lambda_{\min}G(t,0)\ge c g^2 A^{-\max(t,N-t)},\qquad
 c_2(t)\ge c g^2 A^{-\min(t,N-t)}.                                  \tag{2}
$$

## Translated magnetic tests

Use the triangular representation $F=C_F C_F^*$, $T=(\sqrt v C_F)^* K_\beta(\sqrt v C_F)$ and set $b_y=C_F^{-1}c_y C_F$. The color and two canonical spin slots at a site $y$ are understood. The coherent column is $(\epsilon\bar\psi^T,\psi)^T$. In the [transfer convention (2)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md), $\gamma_0=\operatorname{diag}(I,-I)$, the lower electric output uses $i\sigma_i\epsilon\,(b_y^*)^T$, and a lower magnetic plane $kl$, $k<l$, uses $P b_y$ with $P=\sigma_k\sigma_l$. The two temporal spin conventions can be compared explicitly. For the chiral frame $\gamma_0=\left(\begin{smallmatrix}0&I\\ I&0\end{smallmatrix}\right)$, $C=\gamma_2\gamma_0$, apply $U=i\left(\begin{smallmatrix}I&I\\-I&I\end{smallmatrix}\right)/\sqrt2$ to the entire spinor, $\gamma_\mu\mapsto U\gamma_\mu U^*$ and $C\mapsto U^{-T}CU^{-1}$. This gives the displayed temporal matrix, leaves the three spatial gamma matrices fixed, and gives $C=\left(\begin{smallmatrix}0&\epsilon\\\epsilon&0\end{smallmatrix}\right)$. Transform the source column as well; the four-output norm is invariant.

For a fixed spatial displacement $z$, transport the original undivided $kl$ clover at $x+z$ back to $x$ along a fixed translated spatial path. Write $h_x$ for this adjoint color vector times $P$. Use as test $X_r$ the adjoint of the $r$th row of $\sum_x e^{i\boldsymbol p\cdot x} h_x b_x$. Both this test and the source preserve physical states. In the actual one-slice trace $\omega$, the ordered magnetic CAR identity gives
$$
 \sum_{r\;\mathrm{two\ spin\ outputs}}\omega(\{X_r^*,X_r\})
 \le C\,\mathbb E\sum_{x\;\mathrm{spatial\ sites}}|h_x|^2\le C Vg^2.       \tag{3}
$$
Indeed its scalar kernel is the spin trace of the test rows against $B_m^{-1}$ with $B_m=(4+m)I-\sum_i(T_i+T_i^*)/2\ge(1+m)I$. The transport is orthogonal and the sum of the four plaquette defects bounds the clover square. [Ordered magnetic CAR](ordered_magnetic_norm.md) · [Full-cap slice law and square integrability](magnetic_bandwidth_scope.md)

The electric primitive on a coherently normalized creator $B$ at $y$ is $\beta Q_E=2B D+(D B)+HB-BH^*$, $H=C_F^{-1}(D C_F)$, where $D$ adds the outgoing-left and incoming-right derivatives for its direction and color. Both $B$ and $X$ are combinations of the same conjugated creators, so $\{B,X\}=0$ pointwise. Differentiating the test gives $D X=[H^*,X]+W$, where $W$ differentiates only its gauge coefficients $h_x^*$. Since $\{B,W\}=0$, on smooth vectors
$$
 \beta\{Q_E,X\}=[B,D X]+[X,H]B+B[X,H^*]
                    =2B W+[X,H+H^*]B.                               \tag{4}
$$
The differential on the input cancels exactly. The identity passes to the thermal trace by the smooth transfer eigenvectors and the two thermal orderings in [the full-current column bound (5)](full_cap_current_columns.md). For the term with $H+H^*$, $\|[b_x^*,H_y+H_y^*]\|\le C e^{-c\operatorname{dist}(x,y)}$. Truncate the odd row about $x$ and the even localized Gaussian tangent about $y$ at one third their distance; disjoint truncations commute, and their operator-norm errors obey the exponential series estimate following (2) of that bound. The scalar part commutes exactly. The expectation of the remaining clover magnitude at $x+z$ is at most $Cg$. Thus the whole commutator in (4), summed over sites before division by $\beta$, has absolute expectation at most $CVg$. Likewise the terms in $W$ differentiating the test transport have total expectation at most $C_z Vg$, since a fixed path has only finitely many incident marked derivatives. These errors divided by $\beta Vg^2=4V$ vanish.

In the clover derivative of $W$ only bounded relative distances $y-x$ occur. In a patch rooted at $x$ its bounded coefficient tends to the derivative at the identity: every fixed rooted link tends to the identity in mean square by the positive spatial plaquette bound. Derivative colors at $y$ rotate into the same root frame, and all colors are contracted. The conjugated product of the two creators is the complete coherently ordered $\bar\psi\bar\psi$ insertion, by the [same-type source ordering (8)](../../b08_complete_current_energy_20261128/integrated/sources/source_transfer_theorem.md). The equal-time hierarchy therefore gives the flat two-creator expectation for each remaining finite displacement. This step holds along any $m_N\to m_*$ in the cap. In detail, the [uniform Fock bounds and trial sector comparison (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md) use only $B_m\ge1-1/2592$ and the uniform finite-range coefficient bounds. Subtracting the same-mass flat norm in both pressure comparisons gives vanishing excitation density even when the mass varies. The rooted annihilator argument then uses the limiting flat one-body matrix at $m_*$, by the uniform polynomial approximation on the same positive interval. Its flat excitation energy is zero only if $B=1$ and all spatial sines vanish, a null set also at $m_*=0$. This identifies the same pure vacuum and the ordered contact along every such sequence. [Equal-time hierarchy and coincident map](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_slice_gluino_hierarchy.md)

## The two test responses

For a sequence $m_N\to m$, $\boldsymbol p_N\to\boldsymbol p$ the limit of $\sum_r\omega(\{Q_r(\boldsymbol p_N),X_r\})/(Vg^2)$ is the $z$ Fourier test, with phase $e^{i\boldsymbol q\cdot z}$, of $a f_E+b f_B$ on the spatial torus with measure $d^3q/(2\pi)^3$. For $h_i=\cos(q_i/2)$, $\widehat q_i=2\sin(q_i/2)$, $w=\sum_i\widehat q_i^2$, put $u=q-p$, $B=1+m+\sum_i(1-\cos u_i)$, $s=\sum_i\sin^2u_i$, $\Delta=\sqrt{(B^2-1-s)^2+4B^2s}$. The exact kernels are
$$
 \begin{aligned}
 f_B(q)&=\frac{6h_k^2h_l^2(\widehat q_k^2+\widehat q_l^2)}
                   {B\sqrt{w(w+4)}},\\
 f_E(q)&=\frac{6h_k h_l\left[h_l\widehat q_k\sin u_k+
                            h_k\widehat q_l\sin u_l\right]}{\Delta}.
 \end{aligned}                                                       \tag{5}
$$
These expressions use the original clover normalization. For the magnetic pairing contract the spin labels against the test plane. Unequal magnetic blades have vanishing two-spin trace, and the trace for the same plane is two. The actual anticommutator of this pair is scalar, with the full $B_m^{-1}$ between the two clovers. Approximate the inverse uniformly by finite polynomials, then remove the two clover clips by uniform integrability on the positive spatial slice. For each fixed approximation the sum has only bounded displacements and each coefficient tends to the rooted Maxwell expectation. The test transport tends to identity in this clipped comparison. The three-color covariance is diagonal. The spatial plane factor at four-momentum is $h_k^2h_l^2(\widehat q_k^2+\widehat q_l^2)/(w+2-2\cos q_0)$. Integration in $q_0$ gives the first line of (5), precisely the translated single-plane version of [the magnetic calculation (6)–(7)](fixed_negative_magnetic_slice.md).

For the electric pairing, the free Wilson inverse in the pinned temporal basis has upper-right block $\sum_j\sigma_j\sin u_j/(B^2+1+s-2B\cos u_0)$. Multiplication by $C^{-1}$ and the conversion $\bar\psi^T=-\epsilon\lambda_{\rm upper}$ give the ordered equal-time covariance $-\sum_j\epsilon\sigma_j\sin u_j/\Delta$. The temporal integration uses $(B^2+1+s)^2-4B^2=\Delta^2$. In the product of (4) the spin contraction for direction $i$ and sine index $j$ is
$$
 \operatorname{tr}\bigl(i\sigma_i\epsilon(-\epsilon\sigma_j)P^*\bigr)
 =2i(\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk}).
$$
With the original $T_j=-i\sigma_j/2$, a link varied by $e^{tT_j}$ in the positive orientation of one leaf contributes $1/4$ to $D F^j_{kl}$ at the identity; reversing the link changes the sign. This follows directly from $F^j_{kl}=-2\operatorname{tr}[T_j\sum_{\rm leaves}(U_P-U_P^*)/8]$. A derivative on the two incident links at $y$ modulated by $e^{iq\cdot y}$ gives the midpoint link wave $2h_i e^{iq\cdot(x+\hat i/2)}$ on the link out of $x$. The four leaf average of its curl at the test center, after removing the common site phase, is
$$
  2i h_k h_l(\delta_{il}h_l\widehat q_k-\delta_{ik}h_k\widehat q_l).
$$
Here $q=p+u$ because the source wave at $y$ multiplies the Fourier kernel of the ordered creator pair at $y,x$. Contract these two displays and use the factor $2/(\beta g^2)=1/2$ from (4) and the three colors to obtain $f_E$. Values at isolated singular momenta have zero integral. The electric integrand is bounded since $\Delta\ge2B\sqrt{s}$. The magnetic numerator is at most $w$ and $B\ge1-1/2592$. Thus every tested coefficient is continuous in mass and momentum by dominated convergence; so is its finite linear combination with any $(a,b)$.

## Independence and propagation

If $\sin p_k\ne0$ choose a plane containing $k$ and take $q$ along that coordinate axis. In (5) $f_E/f_B$ has opposite, nonzero one-sided limits as $q_k\to0$, since $\Delta(-p)>0$ and $\sqrt{w(w+4)}/\widehat q_k$ tends to $2\operatorname{sgn}(q_k)$. If all spatial sines of $p$ vanish and $\Delta(-p)>0$, the ratio tends to zero on this ray, whereas it is nonzero at $q_k=\pi/2$. The remaining case is $m=0,p=0$. For $v=1-\cos q_k$ one has $B=1+v$, $w=2v$, $s=2v-v^2$ and $\Delta^2=4v(2+3v)$. The squared ratio is $(1+v)^2(v+2)/(2+3v)$, with limit $1$ at $v=0$ and value $12/5$ at $v=1$. In each case one can use points where the kernel is continuous and $f_B>0$; continuity in a neighborhood makes almost-everywhere proportionality impossible.

Consequently at each mass, momentum and complex unit direction some plane and some integer offset $z$ have a nonzero Fourier test by uniqueness in $L^1$. By the continuity just proved and compactness, finitely many such physical tests give maximum absolute response bounded uniformly below. Sequential convergence of the normalized thermal pairings established above holds for this finite list also when the source direction varies. It follows from (3) and Cauchy–Schwarz on the transition weights $w_i+w_j$ that the full two-order mass per volume is at least $c g^2$. Apply the [uniform two-sided tail estimate (10)](full_cap_current_columns.md) to retain half this lower bound on a common fixed band, proving (1). Alternatively only the translated magnetic tests need tight tails here: each has the same finite-range half-convolution approximation of [the magnetic bandwidth proof](magnetic_bandwidth_scope.md), with its extra fixed transport and translation within a finite patch, and unchanged mean clover-square bound. In the omitted mixed pairing, Cauchy–Schwarz then costs the square root of the product of the test tail and the full source's $O(Vg^2)$ two-order norm.

For $R=\lambda_i/\lambda_j$ the ordered weight in the separated Gram is $(w_i+w_j)R^t/(1+R^N)$. On the band this is at least $(w_i+w_j)A^{-\max(t,N-t)}/2$. For the real full source at zero spatial momentum the four outputs close under adjunction with a unitary spin map. Explicitly a magnetic bottom row and its top partner are related by $\epsilon$ after adjunction; an electric bottom row uses $i\sigma_i\epsilon$, and conjugation by $\epsilon$ on its row adjoint gives $-i\sigma_i$ before the extra minus from $D^*=-D$. The top electric row therefore has the identical adjoint relation. Interchanging the two transfer states in the complete four-output sum hence averages $R^t/(1+R^N)$ with $R^{N-t}/(1+R^N)$. Their sum is at least $A^{-\min(t,N-t)}/2$ on the band. This proves (2) with a possible fixed change of $c$.

At $t=N/3$ the [joint two-history error (9)](full_cap_current_columns.md) now gives for any $L\ge0$, uniformly on the full mass cap,
$$
 \frac{|P-P^{[L]}|+|\widehat\delta-\widehat\delta^{[L]}|}{c_2(N/3)^2}
 \le C e^L\exp[-N(L-2\log A)/3].                                   \tag{6}
$$
Here the cutoff retains $|E_1|+|E_2|\le L$, with $E_1,E_2$ the two independently summed log transfer ratios. A fixed $L>2\log A$ thus controls both original products with exponentially small relative error in $c_2^2$ units. The sign and the nonvanishing of the retained fitting determinant are separate estimates.

[Exact spin, derivative, and transfer checks](check_full_current_fixed_band.py)

## Relative time differences on the physical cut

The spectral weights of any normalized complex source direction at $t=N/3$, divided by their own propagated mass, form a probability measure. Its contribution from $|E|>L$, $E=\log R$, after multiplication by $e^{h|E|}$ for any fixed $h\ge0$, is bounded by
$$
 C e^{hL}\exp[-t(L-2\log A)],\qquad t>h.                              \tag{7}
$$
Indeed $R^t/(1+R^N)\le e^{-t|E|}$, the undamped two-order mass is at most $C g^2$, and (2) bounds the normalization from below. For the real full current $c_2$ the exponent uses $L-\log A$. All constants are uniform on the mass cap. This also proves (7) for each spatial momentum with the $2\log A$ threshold, since the unsymmetrized first inequality in (2) follows from (1) at every momentum.

For example the original centered-current relative square is
$$
 \frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}
 =\mathbb E_t\sinh^2(E).
$$
On $|E|\le L$ bound the integrand by $\sinh^2 L$ and on its complement apply (7) with $h=2$. Send $N\to\infty$ first and $L\downarrow\log A$ second. The upper limit is at most $\sinh^2(\log A)$, uniformly in $m$. For an arbitrary complex current direction the same relative square, with its scalar Gram quadratic form replacing $c_2$, has upper limit at most $\sinh^2(2\log A)$ uniformly also in momentum and direction. Thus the positive semidefinite centered-difference Gram at this physical cut is bounded in the original propagated Gram norm by a constant independent of the cutoff. [Original relative centered square](../electric_magnetic_gram.md#centered-time-differences-relative-to-the-complete-current)

## Number of center faces on the October forest interval

On the [October forest interval](../sparse_center_current.md) with $4/K>1/2$, restrict each history to disagreements on at most $\lceil L N/\log N\rceil$ center faces, $L>0$. The original rooted-component count for total area $j$ is at most $C^j(36eN^4/j)^{j/6}$. For $j\ge L N/\log N$ its $j$th root is at most $C_L N^{1/2}(\log N)^{1/6}$. Multiply by the prescribed-set forest bound $[C_\gamma(1+\log N)^6 e^{-\gamma\beta}]^j$, sum the geometric tail and take $\gamma\uparrow1$ after $N\to\infty$. Both absolute vacuum and cofactor omission errors have upper logarithmic rate $-L(4/K-1/2)$ at speed $N$. The fixed polynomial factors cost zero on this scale. Each restricted history keeps its own signed normalization. Telescoping the two products and applying (2), the larger of the relative complex Gram error and the two Ward product errors in actual $c_2^2$ units has upper rate at most
$$
 \frac23\log A-L(4/K-1/2) .                                           \tag{8}
$$
In particular, at $K=1$ any $L>4\log A/21$ suffices for exponential decay. On a supplied maximizing adjoint lift the number of retained relative plaquette signatures has upper logarithmic rate $L/2$ at speed $N$: the function $j\log(36eN^4/j)$ is increasing up to the cutoff, so the same component count at the last integer bounds the sum up to its polynomial number of terms. The unrestricted adjoint integrals and their original Ward products are still required.

## The two temporal-spin normalizations

The lower-spin proof of (1) also bounds the upper-spin two-order mass for arbitrary $(a,b)$ and spatial momentum. Indeed adjunction maps a lower row at $(-\boldsymbol p,\bar a,\bar b)$ to the corresponding upper row at $(\boldsymbol p,a,b)$ by the fixed unitary $\epsilon$ above. The band and $w_i+w_j$ are invariant under index exchange. Hence each of the two temporal-spin Gram matrices separately has least eigenvalue at least $c g^2 A^{-\max(t,N-t)}$ at disjoint cuts, including all spatial momenta and cap masses.

For the real complete source at zero spatial momentum put $p_\sigma=(c_2+\sigma c_1)/2$, the original projected positive squares. The two projections use opposite orderings of the same lower-row transition measure from (1) divided by $V$. On the band the geometric mean of the two weight functions obeys
$$
 \sqrt{\frac{R^t}{1+R^N}\frac{R^{N-t}}{1+R^N}}
 =\frac{R^{N/2}}{1+R^N}\ge\frac12 A^{-N/2}.
$$
Cauchy–Schwarz on that common measure yields $p_+(t)p_-(t)\ge c g^4 A^{-N}$ at every disjoint cut. Thus in the actual spin normalization used in the [endpoint sign test](../physical_period/positive_mass_spin_order.md), both vacuum-normalized joint truncation errors at $N/3$, divided by $p_+p_-$, have upper bound $C e^L\exp[-N(L-3\log A)/3]$. This controls the two original signed products relative to the product of the two spin norms even in the presence of a large spin imbalance.

## Lower derivative bounds on the forest interval

The [recovered separated odd-source estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md) gives each original electric, magnetic and mixed projected scalar entry at $t=N/3$ absolute upper bound $C N^p e^{-c_0N/\beta}$ throughout its mass interval. Summing spatial phases of modulus one costs at most the original polynomial. For any fixed $0<\eta<3c_0/4$, each term with $|E|<\eta/\beta$ has propagation weight at least $e^{-2N\eta/(3\beta)}/2$ times its two-order weight. The total two-order mass per volume there is thus $O(N^p e^{-c_0N/(2\beta)})=o(g^2)$ for all complex directions and each spin. Removing that interval in (1) leaves at least $c g^2$ on $\eta/\beta\le|E|\le\log A$.

For a real unit source direction $v=(a,b)$ at zero spatial momentum write $G_v(t)=v^*G(t,0)v$. The four outputs close under adjunction as above. In its folded pair with energy $|E|$, the negative centered first difference multiplies the positive selfcorrelation by $\sinh |E|\tanh[(N/2-t)|E|]$, and the centered derivative square by $\sinh^2E$. All folded contributions to each are nonnegative. On the remaining band the former multiplier is at least $c/\beta$ and the latter at least $c/\beta^2$, while propagation costs at most $A^t$ in the denominator. Consequently at $t=N/3$ the actual inequalities
$$
 -\partial_0^c G_v(t)\ge c g^2\beta^{-1}A^{-t},\qquad
 \frac{G_v(t-2)+G_v(t+2)-2G_v(t)}4\ge c g^2\beta^{-2}A^{-t}         \tag{9}
$$
hold uniformly on the **whole real electric–magnetic source plane**, including the complete current. For each separate temporal spin and each complex direction at every momentum the centered square has the same lower bound with $A^{-2t}$ in place of $A^{-t}$, by the unsymmetrized first inequality in (2). This extends the [magnetic and small-electric-admixture result (4)](ward_spin_readouts.md) without perturbing the source coefficients. In particular the real two-by-two form $-\partial_0^c G$ is quantitatively positive definite on the forest interval. Its lower bound concerns the reflected full spin sum.

## Spatial inversion and the four-output Gram

The [reality argument at zero spatial momentum](full_current_fixed_band_scope.md) extends to every spatial momentum by parity of the original spatial torus. Invert all three spatial coordinates $x\mapsto-x$ at fixed time. Replace $U_i(x)$ by $U_i(-x-\hat i)^*$ on spatial bonds and $U_0(x)$ by $U_0(-x)$ on temporal bonds. The fermion change on the spin fiber is $i\gamma_0$, which has determinant one and $(i\gamma_0)^T C(i\gamma_0)=C$. It preserves the Majorana Berezin measure and temporal seam. Conjugating the Wilson operator by $i\gamma_0$ reverses all three spatial gamma matrices. The reflected spatial difference reverses each corresponding spatial hop. Inverting the original four clover leaves negates $F_{0i}$ and preserves $F_{kl}$ at the reflected base, with the spatial link reversals included. Conjugation by $i\gamma_0$ has exactly those signs on the electric and magnetic blades. Thus each complete source group transforms by the same spin unitary $i\gamma_0$, also after projection on either temporal spin. Haar invariance and the invariance of the Wilson action give entrywise $G(t,p)=G(t,-p)$ at the separated physical cuts.

In the temporal spin basis complex conjugation followed by $\operatorname{diag}(\epsilon,\epsilon)$ fixes all four gamma matrices, since $\epsilon\overline{\sigma_i}\epsilon^{-1}=-\sigma_i$. The adjoint hops, clover coefficients and seam signs are real. Consequently the directed spin traces at fixed spatial displacement are real, by conjugating the trace, also for the complementary cofactor by continuation. The reflected plane readouts use real exterior signs and temporal spin projectors. Restoring the spatial wave proves $\overline{G(t,p)}=G(t,-p)$. Thus $G(t,p)$ is real symmetric for every momentum at each separated physical cut.

Adjunction of all four outputs sends $(p,a,b)$ to $(-p,\bar a,\bar b)$ and exchanges $t$ and $N-t$. The two symmetries just proved give $G_v(t,p)=G_v(N-t,p)$ for any complex $v$. Average these two scalar equalities in their single-source spectral representation. The multiplier of the two-order mass becomes $(R^t+R^{N-t})/[2(1+R^N)]$ for that same $v,p$. Equations (1) and (7) now give
$$
 \lambda_{\min}G(t,p)\ge c g^2 A^{-\min(t,N-t)}
 \quad\text{for every spatial momentum and complex direction}.        \tag{10}
$$
In (7) the $\log A$ threshold therefore suffices for the complete four-output relative spectral tail at all momenta and all complex directions. On the forest interval apply the same averaging separately at the five physical cuts $t,t\pm1,t\pm2$. This gives the positive folded difference multipliers used in (9) and extends both of (9)'s lower bounds to **every complex direction at every spatial momentum** for the full four-output Gram. The two temporal-spin projections individually still use their distinct directed weights.
