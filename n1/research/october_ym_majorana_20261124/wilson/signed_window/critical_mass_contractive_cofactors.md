# A simultaneous contraction bound for all original Wilson cofactors

In the [original time-local spatial spectral lift](critical_mass_spatial_spectral_lift.md), let $P$ be the direct sum over time of the spectral projections of the spatial half Laplacian on $[0,d]$, and let $D=D_m+dP$ denote the comparison Dirac matrix. Write $H=(D+D^*)/2$ and $h=m+d>0$. If $t>0$ and $d+2t\le2h$, every original history satisfies, at every allowed degree $2k$,
$$
              t^k F_k(m)\le \operatorname{Pf}_{\rm aux}.
$$
Here $F_k(m)$ is the comass of the original degree-$2k$ complementary Majorana tensor and $\operatorname{Pf}_{\rm aux}$ is the positive Pfaffian of $D$ with the original charge-conjugation factor and orientation. In particular one positive Pfaffian controls $\max_k t^k F_k(m)$ on every background, including singular strata. The complete positive transfer and its original normalization satisfy
$$
 \frac{Z_{F_k(m)}}{Z_m}\le t^{-k}\exp[Cnd(1+N^3d^{3/2})],
 \qquad
 \frac{Z_{\max_k t^k F_k(m)}}{Z_m}\le\exp[Cnd(1+N^3d^{3/2})].
$$
At cubic physical logarithmic running and every prescribed $|m|\le M/\beta$ choose $d=(2M+2)/\beta$ and $t=1/\beta$, so $0<d\le1/4$ at sufficiently large $N$ and $2h-d\ge2/\beta$. The intensive log cost is then at most $C_M\beta^{-5/2}$ throughout this range, for all source degrees together. The result bounds the true signed normalization at these masses.

**A contraction for rectangular source channels.** Regard $J$ as the isometric inclusion of $\operatorname{ran}P$ into the full spin-color space, so $JJ^*=P$. For $l=2k$, let $U,V$ be any two isometries from $\mathbb C^l$ to the full spin-color space, with independent source-channel labels. Form the map from $\operatorname{ran}P\oplus\mathbb C^l\oplus\mathbb C^l$ by its three columns
$$
              E=[\sqrt d\,J,\ \sqrt t\,V,\ \sqrt t\,U].
$$
The auxiliary Hermitian part is at least $hI$ and hence $EE^*=dP+tVV^*+tUU^*\le(d+2t)I\le2H$. The identity $D^{-1}+D^{-*}=D^{-*}(2H)D^{-1}$ gives
$$
 I-(I-E^*D^{-1}E)^*(I-E^*D^{-1}E)
     =E^*D^{-*}(2H-EE^*)D^{-1}E\ge0.
$$
Thus every square cross-compression from equally many input and output channels has determinant of modulus at most one. Use as inputs the $J,U$ channels and as outputs the $J,V$ channels. The common identity acts only on their $J,J$ block; the independent copies of $\mathbb C^l$ give a zero lower-right identity block even if the ranges of $U,V$ overlap.

The determinant of the bordered matrix
$$
 \begin{pmatrix}
   D &\sqrt d\,J&\sqrt t\,U\\
   \sqrt d\,J^*&I&0\\
   \sqrt t\,V^*&0&0
 \end{pmatrix}
$$
equals $\det D$ times this cross-compression determinant by Schur elimination of $D$. Eliminating the middle identity instead gives the determinant of the two-by-two bordered matrix with top-left block $D_m$, top-right $\sqrt t\,U$, bottom-left $\sqrt t\,V^*$ and zero bottom-right block. Choose the columns of $U$ and $V$ to be the omitted $l$ left and right singular vectors of $D_m$ for its $l$ smallest singular values. In the full singular bases, the absolute bordered determinant equals $t^l$ times the product of the largest remaining singular values, by expansion in the added orthonormal coordinates. This equality includes zero singular values and $l$ equal to the full dimension. Unitary multiplication by charge conjugation preserves singular values and the skew Majorana matrix has them in equal pairs. The remaining product is therefore $F_k(m)^2$, while $|\det D|=\operatorname{Pf}_{\rm aux}^2$. Taking square roots gives the pointwise estimate. For $k=0$ no external channels are needed.

At each slice the original spatial rank bound is $C(1+N^3 d^{3/2})$. The real spin-independent spectral lift alters only the middle complementary-occupation factor, by a ratio at most $(1+d/(1+m))^{\operatorname{rank}P_s}$, and the two original pair shears are unchanged. Hence the actual physical transfer trace bounds $Z_{\rm aux}/Z_m$ by the displayed exponential for $-d<m$ and the stated $d\le1/4$. Integration yields both inequalities. With $n=N$, $N^3/\beta^{3/2}\to\infty$ on the stated logarithmic running, so their common exponent is bounded by $C_M N^4/\beta^{5/2}$.
