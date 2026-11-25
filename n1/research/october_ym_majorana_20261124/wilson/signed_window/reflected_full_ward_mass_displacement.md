# Positive displacement of the full reflected two-current Ward mass

Use the [two reflected spectators](reflected_physical_ward_gram.md) for the complete $\chi,\nabla^b_\mu T_\mu,\nabla^b_\mu S_\mu$ at fixed spatial position. All three include every original clover plane, and the divergences include all four directions and both split endpoints. Write $R$ for the empty fine-time gap. Use the real parts of the spin-summed reflected correlations to fit the two real parameters $z,b$ in $\nabla^b_\mu S_\mu+z\nabla^b_\mu T_\mu=b\chi$ against the two stated spectators. The real Gram has the same lower bounds on real coefficient vectors as the Hermitian Gram.

In the genuine Wilson thermal ensemble with $g^2=K/\log N$, $K>0$, and $-d_0(\beta)/2\le m_N\le u_N$ for any prescribed $u_N\downarrow0$, there is a common $L_N\to\infty$, $L_N\le\sqrt N$, such that for every integer sequence $R_N\to\infty$, $R_N\le L_N$,
$$
                         R_N^4 b_N(R_N)\ \longrightarrow\ 72,
 \qquad                         |z_N(R_N)|\le C R_N^{-2}.
$$
The fitted mass is positive throughout that mass window on these sequences. Its displacement comes from the **massless Wilson propagator at separated points** in the limiting free tensor. The gauge coupling is the physical logarithmic trajectory, while the separations in this sign theorem shrink in physical units.

**The spin trace.** In the [free positive two-particle spectral integral](reflected_physical_ward_gram_review.md) denote the three clover and current matrices by $M_\chi,M_T,M_S$, in that order, and the massless positive-time spin projector at spatial gluino momentum $\boldsymbol k$ by $P$. Common positive normalization, polarization and color sums are understood. At the positive poles, $\gamma\cdot\sin k\,P=i W(k)P$ for the original Wilson scalar $W$, and hence the exact split divergence gives
$$
 M_S P= W(k)\,M_\chi P-i M_\chi\,\gamma\cdot\sin q\,P ,
 \qquad
 W(k)=\frac{[\sum_j(1-\cos k_j)]^2+\sum_j(1-\cos k_j)^2}
             {2[1+\sum_j(1-\cos k_j)]}.
                                                               \tag{1}
$$
The sums in (1) label the three spatial momentum coordinates. The actual clover matrix is even in Clifford degree. The second matrix $-i M_\chi\gamma\cdot\sin q$ is odd and has norm at most $C|\boldsymbol q|^4$ at small photon momentum, by the exact transverse clover identity in the cited spectral calculation. The mixing matrix $M_T$ is odd and has norm at most $C(|\boldsymbol q|+|\boldsymbol k|)^2$.

For any odd Clifford matrix $B$, anticommutation with $\gamma_5$ implies that its trace against every even matrix is zero. The sole odd part of $P$ is $W(k)\gamma_0/(2\sinh E_{\rm f})$, of norm at most $C|\boldsymbol k|^3$. Consequently in the positive trace integral the $\chi,T$ cross entry contains this extra factor. In the $\chi,S$ entry it occurs in the second term of (1), while the first term gives exactly $W(k)\operatorname{tr}(P M_\chi^\dagger M_\chi)$. Write $G_{XY}$ for the real reflected free entries at gap $R$. With $H=|\boldsymbol k|+|\boldsymbol q|$ the unweighted measure near zero is bounded by $C\,d^3\boldsymbol q\,d^3\boldsymbol k/|\boldsymbol q|$ and the time weight by $C e^{-cRH}$. The smooth high-momentum part is exponentially small; each cluster has fixed padding. It follows that
$$
 \begin{aligned}
 G_{\chi T}&=O(R^{-11}),&
 G_{\chi S}
    &=\int W(k)\operatorname{tr}(P M_\chi^\dagger M_\chi)
                       \,d\mu_R+O(R^{-13}),\\
 |G_{TS}|&\le C R^{-11},&
 cR^{-9}&\le G_{TT}\le C R^{-9},\qquad cR^{-7}\le G_{\chi\chi}\le CR^{-7}.
 \end{aligned}
$$
Here $d\mu_R$ denotes the same exact positive residue and propagation weight used for $G_{\chi\chi}$, including the original common normalizations. For example, the $\chi,T$ estimate has powers $5+1+2+3=11$ and the $\chi,S$ error has powers $5+1+4+3=13$. The $T,S$ estimate uses the two on-shell column bounds and Cauchy–Schwarz. Eliminating the mixing current from the real Gram fit gives exactly
$$
 b_{\rm free}(R)=
 \frac{G_{\chi S}-G_{\chi T}G_{TS}/G_{TT}}
      {G_{\chi\chi}-G_{\chi T}^2/G_{TT}}.
$$
Its numerator differs from the displayed $W$ integral by $O(R^{-13})$, and its denominator differs from $G_{\chi\chi}$ by $O(R^{-13})$.

**The coefficient.** Scale the photon and gluino spatial momenta by $1/R$ in the ratio of the $W$-weighted $\chi$ integral to the unweighted one. Dominated convergence follows from the preceding exponential and pole bounds. The limiting trace is positive on an open set by the shell test. The leading spin projector $P$ is a constant half-identity plus a term linear in the **unit gluino momentum**, and the leading gluino residue is independent of the direction and magnitude of this momentum. The leading clover matrix only depends on the photon. Thus integration over the gluino angles kills the directional term of $P$, also with the even factor
$$
 R^4W(\boldsymbol k/R)\ \longrightarrow\
            \frac{|\boldsymbol k|^4+\sum_j k_j^4}{8}.
$$
The angular average of this last expression on a sphere of radius $r$ is $r^4/5$ since the mean fourth power of one coordinate of a unit three-vector is $1/5$. The positive common photon integral cancels. The time factor for the gluino is $e^{-r}$ in the scaled gap. Consequently
$$
 \lim_{R\to\infty} R^4 b_{\rm free}(R)
 =\frac{\int_0^\infty r^6 e^{-r}\,dr}{5\int_0^\infty r^2e^{-r}\,dr}
 =\frac{6!}{5\cdot2!}=72.
$$
The second fitted equation gives $z=(bG_{T\chi}-G_{TS})/G_{TT}$ and hence the stated mixing bound.

**Original signed sources.** Each fixed-gap matrix entry tends to the corresponding free value by the fixed-patch microscopic theorem, uniformly on the given shrinking mass intervals by subsequences. Choose increasing cutoff thresholds so that for every $1\le R\le j$ all entry errors are below $j^{-15}$ and the thresholds exceed $j^2$. Their increasing inverse supplies a common $L_N$. On each such sequence the original signed entries have errors $o(R^{-13})$, so the same Gram determinant, real fit and limiting coefficient follow. The construction controls the complete current correlations despite the singular set of background Wilson matrices. At a fixed nonzero physical separation only the positive denominator and spectral estimates in the two-spectator theorem have been proved.
