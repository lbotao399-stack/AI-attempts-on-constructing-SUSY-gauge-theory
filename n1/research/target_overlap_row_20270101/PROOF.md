# A volume-independent bound for the differentiated overlap row

All formulas below use the cut of `Paper.overlap`. When a law enters, it is `Paper.expectation` on the doubled grid, with opposite seam and the same $\beta,c$ in numerator and denominator. The [assembled source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal/overlay/Paper) and [source table](upstream.tsv) fix the conventions.

## 1. Analytic neighborhood

For the Hermitian Wilson matrix $H$ of any regular field, the imported band theorem gives $\|H\|\le16$ and $\|S(H)\|\le511/512$ for $S(T)=I-T^2/256$. Take $r=1023/1024$. For any complex matrix $Z$ of norm at most $1/256$, one has
$$
 \|H+Z\|\le17,\qquad
 \|S(H+Z)\|\le 511/512+33/256^2<r .
$$
Indeed $(H+Z)^2-H^2=(H+Z)Z+ZH$. No commutativity or normality of the perturbed matrix is used.

Let $P$ be the projector series and $P_m$ its truncation after $m$ terms in the inverse square root. For any direction $K$, the restriction to $H+zK$ is holomorphic on the open set $\|S(H+zK)\|<r$. Each summand of the inverse square root series is polynomial there and bounded in norm by $r^k$. For $K\ne0$, the closed disk of radius $1/(256\|K\|)$ lies inside this open set. On it
$$
 \|P-P_m\|\le(17/32)(1-r)^{-1}r^m=544r^m .
$$
The norm estimate for the complex derivative at zero, followed by restriction to the real axis and uniqueness of the derivative, gives
$$
 \|dP_H(K)-d(P_m)_H(K)\|\le139264\|K\|r^m .
$$
For $K=0$ this follows from linearity. See [Disk](TargetOverlapRow/Disk.lean), [Analytic](TargetOverlapRow/Analytic.lean), [Cauchy](TargetOverlapRow/Cauchy.lean) and [Tangent](TargetOverlapRow/Tangent.lean).

## 2. One oriented link

Use $u_a(t)=\cos(t)I+i\sin(t)\sigma_a$ on the left of the stored link $e$. The exact matrix identity
$$
 \operatorname{ad}(i\sigma_a)=\operatorname{Ad}(u_a(\pi/4))-
 \operatorname{Ad}(u_a(-\pi/4))
$$
follows by multiplying out the two conjugations on every Pauli matrix. The differentiated hop is therefore the difference of two unitary signed hops, of norm at most two. The sign across the seam is unchanged in this subtraction. Only the direction of $e$ contributes. Taking half the sum and half the difference with the adjoint, and using norm one for the spin matrices, gives $\|H'\|\le4$. Thus $A=557056$ bounds the error in the overlap derivative $L$ in the form $\|L-L_m\|\le Ar^m$. At $m=0$, the polynomial projector is constant.

Let $x$ be the row site. If either endpoint of $e$ lies outside the closed periodic ball of radius $1+2m$ at $x$, every real turn of $e$ leaves the links with both endpoints in that ball unchanged. The imported finite propagation theorem makes each entry of this polynomial row constant along the turn. If the column site is outside the ball the entry is identically zero. Differentiating these polynomial identities gives the exact zeros of $L_m$. No open neighborhood of regular fields is required for the polynomial identity. The passage to the genuine tangent of the doubled law uses continuity and a neighborhood of **nonzero Wilson density** in [Doubled](TargetOverlapRow/Doubled.lean).

For a row $v$ supported on the first class of sites one has $vL_m=0$. Applying the adjoint operator bound to the conjugate vector gives
$$
 \sum_k\left|\sum_l v_l L_{lk}\right|^2\le (Ar^m)^2\sum_l|v_l|^2 .
$$
This allows a field-dependent row before integration. See [Quarter](TargetOverlapRow/Quarter.lean), [Shift](TargetOverlapRow/Shift.lean), [Hermitian](TargetOverlapRow/Hermitian.lean), [Footprint](TargetOverlapRow/Footprint.lean), [Support](TargetOverlapRow/Support.lean), [Overlap](TargetOverlapRow/Overlap.lean), [Uniform](TargetOverlapRow/Uniform.lean) and [Row](TargetOverlapRow/Row.lean).

## 3. The two-slot density

Use $C$ for the target charge lifted to the lattice. In the [ordered mass argument](../target_mass_coefficients_20270101/PROOF.md), $X_{ik}$ is the raw density of $\lambda_i\lambda_k$, $Y=X-Cp_0$, $D$ is the overlap and $p_j$ is the density of the coefficient of $z^j$ for $D+z(1-D)$. All densities include the Wilson factor and a single division by the same unmarked vacuum. At fixed links put $M=CD$ and $R=C(1-D)$. The identities
$$
 M^*M+R^*R=I,\qquad MX=-p_0 I,\qquad RX=CY
$$
give $X^*X=p_0^2 I+Y^*Y$. These equalities hold on the nonzero Wilson support, and the claimed Gram identity extends by zero. The diagonal is a **row** square by skew symmetry. In a skew matrix the off-diagonal entries of one row and their transposes occupy disjoint positions, and its diagonal vanishes. Hence
$$
 \sum_k|X_{ik}|^2=p_0^2+\sum_k |Y_{ik}|^2
 \le p_0^2+\tfrac12\|Y\|_F^2 .
$$
Under `OnSupport` the $p_1$ term vanishes. By the exact square $\|Y\|_F^2=2p_1^2+4p_0p_2$ and positivity, the raw row has norm at most $\sqrt{p_0(p_0+2p_2)}$. The integral of this majorant is at most $\sqrt{1+2Q}$ by Cauchy–Schwarz, since $\int p_0=1$ and $\int p_2=Q$. This never divides by a fixed-field Pfaffian. The [centered deletion alone](TargetOverlapRow/Reading.lean) instead uses $\|Y\|_F$ and has integrated absolute cost at most $2BAr^m\sqrt Q$ for a row of norm at most $B$.

## 4. Keeping the scalar contact

For comparison with [the original equation (4)](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md), use [the target phase convention](../native_referee_source_packet111_20261230/PR1639-Step25-actual-raw-exact-separated-variation-to-centered-Wick-equation-deletions-dec30.md). Thus $C=-C_{\rm orig}=C_{\rm orig}^{-1}$. The constant term of the centered pair is $-C_{ik}$. Differentiate skewness of $D C$ along a genuine fine-link turn on the nonzero support. It gives $(LC)^T=-LC$ and therefore
$$
 (LC)_{il}=\sum_k L_{lk} C_{ik}.
$$
Consequently the following addition must precede the absolute value
$$
 \sum_k L_{lk}(\lambda_i\lambda_k-C_{ik})+(LC)_{il}
     =\sum_k L_{lk}\lambda_i\lambda_k .
$$
[Transport](TargetOverlapRow/Transport.lean) and [Contact](TargetOverlapRow/Contact.lean) prove this, also after right multiplication by the exterior derivative of an arbitrary spectator and summation in $l$. No two-deletion term is discarded for a general word.

Now take the actual strength letter $\sum_l v_l\lambda_l$ at $y$. Its sole derivative is $v_l$, its second derivative vanishes, and the three coefficients of its oriented plaquette have absolute value at most one each. In particular the left versus right derivative convention gives the same one-letter result. The [combined density](TargetOverlapRow/Joint.lean) is $\sum_k(vL)_kX_{ik}$. Cauchy–Schwarz at fixed field and the preceding majorant give the claimed integrated cost. The [measurability proof](TargetOverlapRow/Integrate.lean) uses the regular-set indicator only on the coefficient row, where it does not change any weighted value.

## 5. The two links at the site

For $i=(x,s,a)$ use $e=(x,\mu)$ and $e'=(x-\hat\mu,\mu)$. As in [the site force (2)](../overlap_adjoint_20261205/ward20_current_and_defect.md), the second row is summed with $(\operatorname{Ad}V_{e'}^{-1})_{ab}$ inside the integral. Here $V$ is the actual product of the two fine links. Distance from $y$ to $x$ controls an endpoint of **each** link. A unitary color row has absolute sum at most $\sqrt3$. For the turn $u_a(-t/2)$ the tangent is $-i\sigma_a/2$, so the two negative deletion signs and $g^2/2$ give the signed multiple $-1/\beta$ in [`normalized`](TargetOverlapRow/Symmetric.lean). This proves the bound with the constants stated in the [overview](README.md). The one-array substitution uses precisely [the ordered bilinear estimate](../target_centered_susceptibility_20270101/TargetCenteredSusceptibility/Array.lean).

This application is a doubled-lattice specialization of the two indicated deletion terms. It does not transport a physical estimate from a different law, replace a symmetrized clover by one plaquette, or infer a uniform mass reading from separated test bounds.
