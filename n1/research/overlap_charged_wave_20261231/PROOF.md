# The even charged column and the two-leg equation

This note explains the Lean proofs, then identifies the inputs that must still be supplied by the physical construction. The original references are the [running witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md), its [discussion of the charged fields](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#L407-L494), the [lattice correlation](../lattice_gap_statement_20261229/LatticeGap/Limit.lean) and the [previous scalar test](../overlap_sparse_running_20261231/PROOF.md).

## 1. The observation can lie on a single line

Fix a selection $s$ of a programme and suppose the selected theory has zero vacuum energy. We are trying to rule out simultaneous cancellation of the two anomaly terms. Work under that cancellation **only within the contradiction**. The estimates below which will contradict it must be obtained independently.

In the notation of [Direction](ChargedWave/Direction.lean), `Eligible T u` means
$$
 u\in U=T.\mathrm{dim}(6)\cap\ker(T.\mathrm{par}-1).
$$
The chiral label conditions put both named fields in $U$. The naming map is linear. Thus any two fixed complex linear combinations of the two names have eligible images, even when the combinations coincide. Their coefficients can depend on the selection. They cannot change with the probing scale.

[Exclude](ChargedWave/Exclude.lean) starts with any fixed eligible images. It adapts the [dilation calculation](../overlap_sparse_running_20261231/SparseRunning/Anomaly.lean) up to the observation. Under cancellation the trace vanishes. The original dilation identity acts on all of $U$, and the cluster bound supplies a common power error on any basis of this finite-dimensional space. If $M$ is the matrix of the shifted dilation on the basis labels, the scaled two-point array satisfies
$$
   rF'(r) = -(MF(r)+F(r)M^{\mathsf T}) + E(r),
   \qquad \|E(r)\|=O(r^\gamma),\quad \gamma>0.
$$
The entries use the same ordered profiles throughout. If $x,y$ are the coordinates of the two eligible images, the observation is $x^{\mathsf T}F(r)y$. In particular $x=y$ works. No relation such as $Mx\in\mathbb Cx$ is used. The [two-leg theorem](../overlap_sparse_running_20261231/SparseRunning/Tensor.lean) rules out the following conjunction for $r_m=\exp(-hm)$ with $h>0$.

* Arbitrarily late blocks of length $\dim U(\dim U+1)/2$ have arbitrarily small observations in modulus throughout.
* No $C>0$ and $0<\rho<1$ bound all their moduli by $C\rho^m$.

The short-distance frame gives $\dim U\le 6$ by the earlier dimension proof. The use of the frame is confined here to the bound on length. The input `Pair` uses the minimum of the triangular number and 21. In dimension zero the second test cannot hold.

The ordered correlations at the chosen finite labels converge successively by selection. The [finite test equivalence](../overlap_sparse_running_20261231/SparseRunning/Native.lean) applies to these labels without a membership assumption. This allows the same period and cutoff for all offsets in a block. At a fixed scale the cutoff limit comes first, then the period limit. No exchange with the limit of large $m$ is involved.

## 2. Undivided readings and the sum

On a fixed period and cutoff put $Z$ equal to its original vacuum integral, and write $W_1,W_2,W_{12}$ for the single and ordered double integrals with the same subtraction. Use the dilated profiles $f_r,g_r$. The subtraction may depend on the lattice, label and profile. By [Raw](../overlap_sparse_running_20261231/SparseRunning/Raw.lean) and [Bilinear](ChargedWave/Bilinear.lean) the centered scaled correlation $F_m(v,w)$ is complex **bilinear** and
$$
   |W_{12} Z-W_1 W_2| = r_m^2 |Z|^2 |F_m(v,w)|.
$$
The vacuum does not vanish. This equality also holds with no subtraction. Each $F_m$ in this note still depends on the finite period and cutoff.

Set $v=\phi+\bar\phi$ in the original name roster. [Sum](ChargedWave/Sum.lean) proves for every real $u$
$$
 u^2 |W_{12}(v,v) Z-W_1(v)W_2(v)| =
 r_m^2 |Z|^2 |F_m(uv,uv)|.
$$
Suppose $|F_m(uv,uv)|\le B$ with $u\ge D>0$ at every offset on a block. Taking $D$ large forces the first test. At the first offset only, suppose also that $|F_m(uv,uv)|\ge b>0$ and $u\le K(m+1)^k$. For any prescribed $C,\rho$ as above,
$$
 C\rho^m K^2(m+1)^{2k}<b
$$
for all sufficiently late starts. This gives the second test. The scale $m$ can be chosen anew for each $C,\rho$. No condition at every start or on a gap between good blocks occurs in [Single](ChargedWave/SumBlock.lean). Even on the same block the individual multipliers may differ.

[Even](ChargedWave/Even.lean) gives a convenient version before selection. Assume the two bounds at each late scale with $a(m+1)\le u\le A(m+1)$ and $a>0$, eventually in period and then eventually in cutoff. Taking the intersection of at most 21 tails in that order gives simultaneous offsets. Restricting each tail to a strictly increasing subsequence preserves the assertion. The test functions remain fixed.

## 3. The actual choice of multiplier

The charged block of the original step after removing the common cubic power is
$$
 S_j=L^3M_j=\begin{pmatrix}a_j&b_j\\b_j&a_j\end{pmatrix},
 \qquad \lambda_j=a_j+b_j,\qquad \mu_j=a_j-b_j.
$$
[Steps](ChargedWave/Steps.lean) iterates these real matrices on the two *labels*. Write $z_1,z_2$ for the result at tier $q$ and $u=\prod_{j<q}\lambda_j$, $t=\prod_{j<q}\mu_j$. Then
$$
 z_1+z_2=u(\phi+\bar\phi),\qquad z_1-z_2=t(\phi-\bar\phi).
$$
The first identity holds with no invertibility or sign condition on the second product. In particular the even field can be taken before the small chiral change of basis in (15)–(16), since the change fixes the sum. The [observation of the sum](ChargedWave/Sum.lean) is exactly the response to that transported column. All matrix and field data used at different offsets of a common finite lattice are read from the same lists.

For example, suppose $w=\beta_q/\beta_0$ lies in $[a(m+1),A(m+1)]$ and $\lambda_j>0$ for $j<q$. The [price comparison](ChargedWave/OnePrice.lean)
$$
 \left|\sum_{j<q}\log\lambda_j-\log w\right|\le C
$$
gives $a e^{-C}(m+1)\le u\le Ae^C(m+1)$. This uses only the sum eigenvalue from (3). The running couplings for the intermediate steps are extra physical data. The bare-coupling limit in `Trajectory` by itself supplies no such array. The tier $q=q(m)$ is fixed before taking the two limits, so $q\le N$ holds eventually.

Here is the normalization of the comparison suggested by (14)–(21). Choose the grid with $h=\log L$ and $a_{q+1}<r_m\le a_q$, where $a_q=a_0 L^{-q}$. The finite offset between $q$ and $m$ causes no asymptotic loss. Write $r_m=\sigma a_q$. The common factor on a transported column in (14) is $a_0^4 L^{-q}$. For the two ordered opposite chiralities the free coefficients add, while the equal chiralities give zero. With mesh parameter $h_{\rm lat}$ and the integral $I$ of (18), the predicted response is
$$
 \frac{a_0^8 L^{-2q}\sigma^2}{r_m^2 h_{\rm lat}^4}
          \frac{6 I}{\pi^4}
 = 2\alpha,\qquad
 \alpha=\frac{3a_0^6 I}{\pi^4 h_{\rm lat}^4}.
$$
This calculation identifies the target of the comparison. It does not prove that the interacting lattice attains it. The real-valued bumps in [Profiles](ChargedWave/Profiles.lean) have radii $1/8$, centers at $0$ and half a time unit, supports inside the unit ball and $I>0$. The kernel is nonsingular there. [Sample](ChargedWave/Sample.lean) proves that a fixed error $\le 2\eta\alpha$ with $\eta<1$ suffices, even for a complex reading. The comparison for one such profile suffices by `comparison_even`. The universal test `EvenSource` is one convenient stronger hypothesis. The proof needs no convergence rate.

## 4. Recovering the designated mixed reading as well

The following independent calculation supplies the original `NativePair` when information on both columns is available. Write $v=\phi$, $w=\bar\phi$, $X=u(v+w)$, $Y=t(v-w)$ with $u,t>0$. Set $x=1/u$, $y=1/t$ and
$$
  A=F_m(X,X),\quad D=-F_m(Y,Y),\quad H=F_m(Y,X)-F_m(X,Y).
$$
[Modes](ChargedWave/Modes.lean) gives the exact formula
$$
 4F_m(v,w)=x^2 A + y^2 D + xyH .
$$
The skew term has this order because the slots are ordered. No adjoint or interchange of profiles has been inserted.

Fix $0<c\le b\le B$. Suppose $\Re A,\Re D\ge b$, $\Re H\ge -2(b-c)$ and all three moduli are at most $B$. Then
$$
  c(x^2+y^2) \le 4 |F_m(v,w)|\le \tfrac32 B(x^2+y^2).
$$
For the [lower estimate](ChargedWave/Coercive.lean) the unused real term is at least $(b-c)(x-y)^2$. For the [upper estimate](ChargedWave/Size.lean) use $2xy\le x^2+y^2$. The [examples](ChargedWave/Controls.lean) attain each coefficient with $x=y=1$. Both real diagonal readings can be one with zero mixed value at $c=0$. [Realize](ChargedWave/Realize.lean) realizes the readings by ordered complex bilinear forms.

[Blocks](ChargedWave/Blocks.lean) and [Tests](ChargedWave/Tests.lean) prove the two finite comparisons with the previous names. To make the upper estimate small one needs both products large in this argument. To contradict exponential decay it suffices to bound the growth of $u$ from above at the first offset. The term $y^2$ can be discarded in the lower estimate.

Only a lower estimate on the relative odd product is needed. For instance, if $\lambda_j>0$ and $\mu_j\ge 1/2$, then
$$
 \log\lambda_j-\log\mu_j
 \le (\lambda_j-\mu_j)/\mu_j
 \le 4\max(b_j,0).
$$
Thus a bound $C$ on the sum of the last expressions yields $t\ge e^{-C}u$. [Mixing](ChargedWave/Mixing.lean) also specializes to the quarter caps and the absolute off-diagonal budget. [Pricing](ChargedWave/Pricing.lean) accepts any summable majorant for the latter.

To check the readings with free coefficients, write $Z_1,Z_2$ for the transported labels and $L_{ij}=F_m(Z_i,Z_j)$. For coefficients $\alpha,\delta>0$ it suffices to bound the **sum of the moduli** of
$$
 R=L_{11}+L_{22}-(\alpha-\delta),\qquad
 S=L_{12}-(\alpha+\delta)/2,\qquad
 T=L_{21}-(\alpha+\delta)/2
$$
by $\varepsilon$ with $0<2\varepsilon\le\min(\alpha,\delta)$. Indeed
$$
 A-2\alpha=R+S+T,\qquad D-2\delta=-R+S+T,\qquad H=2(S-T).
$$
This is [Trace](ChargedWave/Trace.lean). In particular no separate error on $L_{11}-L_{22}$ is required. The constants $b=3\varepsilon$, $c=2\varepsilon$ and $B=2\max(\alpha,\delta)+\varepsilon$ work by [Free](ChargedWave/Free.lean). For the limiting basis in (15)–(16), if the real eigenvalue of the change on the difference is $\chi\ne 0$, then the prediction is $\delta=\chi^2\alpha$. [Amplitudes](ChargedWave/Amplitudes.lean) records this sufficient specialization.

## 5. A strict control for the two observations

[Take](ChargedWave/Capped.lean) $a_j=1+1/(2(j+4))$, $b_j=1/(2(j+4))$, $q=m$ and $\beta_j=j+4$. The two quarter caps hold and the even product equals the coupling ratio $(m+4)/4$ exactly. The odd product is one. In particular no uniform positive lower bound on its ratio to the even product survives at late scales.

In $\mathbb C^2$ let $v=(1,1)/2$, $w=(1,-1)/2$, $u=(m+4)/4$ and let $F_m$ be the ordinary bilinear dot product divided by $u^2$. Its two mixed readings on $v,w$ vanish identically. The transported sum is $u(1,0)$ and its diagonal reading is exactly one. These are the [formal equalities](ChargedWave/Separation.lean). They show the logical role of permitting another direction under the stated numerical controls. This example has no claim to a physical gauge history or to the additional rapid off-diagonal estimate of (15).

## 6. Assembly and remaining work

[Charges](ChargedWave/Charges.lean) derives the chiral label rules first, so the plane test can be applied without using the anomaly conclusion. [Finish](ChargedWave/Finish.lean) supplies the new contradiction to the original sector and chiral ring argument. The remaining steps specialize [the earlier construction](../overlap_sparse_running_20261231/SparseRunning/) with `Pair` in the same position throughout. [Previous](ChargedWave/Previous.lean) verifies the direction from the earlier records. The independent inclusion of the sum is the new direction.

The pairing is a statement about finite **renormalized** lattice integrals. To use the running calculation of the notes, the supplied chart has to be the actual transported charged block and must match those names and the same original normalization. In particular (14) is written for the limiting functional. Applying the sufficient finite test requires either a proof for the finite integrals at the stated thresholds or a transfer with strict slack and a common selection. No registration or interacting estimate of this kind is asserted here. The [physical data and estimate counts](README.md#construction-and-gap) are unchanged.
