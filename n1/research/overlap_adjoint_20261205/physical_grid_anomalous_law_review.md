# Independent review of the conditional anomalous four-volume

Issue #305, input main __af483e68__. I checked [the conditional moment theorem](physical_grid_anomalous_law.md), Git blob __17203ce9958a0ad17a5270090af70a22d47dadc7__, on the fixed terminal gauge fiber of the detected index-four seed.

### Fixed roots and the temporary change of frame law

Restrict the seed intermediate averages to a fixed orthonormal basis of its four zero modes. For each intermediate root $Y$, let $B_Y$ denote the resulting matrix after the deterministic seed upper transport into its terminal output, before the factor $k^{-2}$. Different intermediate roots may share an output site; the upper transports are isometries, so $\sum_Y\|B_Y\|_{\rm HS}^2\le4$. Let $F$ be the sum over just the fixed roots. There is one such intermediate root at each terminal site, hence their outputs are orthogonal and $\|F\|_{\rm HS}\le2$. In particular this estimate on the *sum* needs no information about the spatial mass of the seed zero modes.

For the adjoint representation on real three-space, normalized Haar averages of its character $\chi$ and of $\chi^2$ are zero and one respectively. The single-frame likelihood $1+3\lambda k^{-2}\chi$ is positive when $k^2>3\lambda$ since $\chi\ge-1$. Its expectation of the rotation or its inverse is $\lambda k^{-2}I$: conjugation invariance gives a scalar, and the trace average is $3\lambda k^{-2}$. It follows exactly that
$$
 \mathbb E_{\rm biased}(k^2\widetilde Q_b\Pi_0)
 =F+\lambda k^{-2}\sum_{\substack{Y\\\mathrm{free\ roots}}}B_Y
 =\lambda Q_b\Pi_0+(1-\lambda k^{-2})F .
$$
The orthogonality used for $F$ need not hold for the free roots. After centering, independence instead kills their cross terms in the Hilbert–Schmidt variance, giving a bound of four. With $c_0$ the seed detection margin and $\lambda=10/c_0$, the mean has fourth singular value at least $10-2=8$ for the indicated range of $k$. Markov's inequality gives probability at least $3/4$ that the norm of the deviation is at most four. Hence on this event the ideal fourth singular value is at least four.

There are exactly $32^4(k^4-1)$ free angular coordinates. For their product likelihood $\mathcal L$, original Haar expectation gives
$$
 \int\mathcal L^2\,dg
 =(1+9\lambda^2 k^{-4})^{32^4(k^4-1)}
 \le \exp(9\cdot32^4\lambda^2).
$$
For the event just constructed, $\mathbb P_{\rm biased}(A)^2\le\mathbb P_{\rm Haar}(A)\int\mathcal L^2\,dg$. This yields a strictly positive lower bound on its Haar probability independent of $k$. The [actual row and kernel estimate, equation (3)](physical_grid_quartet_volume.md) costs at most $Ck^2(k^{-5/2}+k^{-5})$ after rescaling, eventually less than one, so the fourth singular value of $k^2 Q_b(U')\Pi_0'$ is at least three there. All four singular values occur in the physical projected volume; the product lower bound is therefore $3^4 k^{-8}$.

### Higher moments and the actual angular likelihood

Under ordinary angular Haar the contributions of the free roots to the ideal scaled sum are centered and independently rotated. In the expansion of the $4h$th power of its Hilbert–Schmidt norm, a singleton root gives zero by conditioning on all other roots. A repeated-label partition with multiplicities $m_1,\ldots,m_s\ge2$, $\sum m_j=4h$, costs at most
$$
 \prod_{j=1}^s\sum_{\substack{Y\\\mathrm{free\ roots}}}\|B_Y\|_{\rm HS}^{m_j}
 \le \left(\sum_{\substack{Y\\\mathrm{free\ roots}}}\|B_Y\|_{\rm HS}^2\right)^{2h}
 \le4^{2h}.
$$
The number of partitions is finite at fixed $h$. Adding the deterministic fixed roots and the vanishing scaled Hilbert–Schmidt perturbation gives a uniform bound for the true $4h$th moment. The arithmetic-geometric mean for the four squared singular values gives $k^{8h}g(U')^h\le4^{-2h}\|k^2 Q_b(U')\Pi_0'\|_{\rm HS}^{4h}$. The Haar event with fourth singular value at least three supplies the matching lower moment.

At the seed transverse coordinate the reduced conditional gauge density relative to angular Haar, after normalization, lies between $e^{-2\epsilon_N}$ and $e^{2\epsilon_N}$, with $\epsilon_N\to0$. Thus each two-sided Haar moment estimate survives with the same power under the reduced law. Its positive first moment then allows tilting by the *actual projected volume* to obtain the anomalous conditional law. More generally for any fixed integer $s\ge1$,
$$
 \mathbb E_{\rm anomalous}\,g^s
 =\frac{\mathbb E_{\rm reduced}\,g^{s+1}}{\mathbb E_{\rm reduced}\,g},
 \qquad
 c'_s k^{-8s}\le\mathbb E_{\rm anomalous}\,g^s\le C'_s k^{-8s}.
$$
In particular the original anomalous likelihood relative to the reduced law satisfies $\int(d\mathbb P_{\rm anomalous}/d\mathbb P_{\rm reduced})^2\,d\mathbb P_{\rm reduced}\le C$, by the first two reduced moments. This likelihood is $g/\mathbb E_{\rm reduced}g$; the auxiliary likelihood $\mathcal L$ was used solely to obtain the lower Haar event. Also $\mathbb P_{\rm anomalous}(k^8g\le t)\le t/(k^8\mathbb E_{\rm reduced}g)\le C t$ for $t>0$. These two consequences concern the original anomalous conditional probabilities.

The [fiber integration theorem](physical_grid_haar_transport.md) supplies continuity at the seed transverse point of each frame integral of $a(U)g(U)^j$: at almost every frame the fifth gap and positive collar persist locally, while $g^j\le1$ and the finite-cutoff $a$ is bounded. The positive seed integrals thus extend all bounds for a fixed finite list of moments, with slack, to a single positive open transverse neighborhood at each sufficiently large cutoff. Its mass under the unrestricted gauge integral is not estimated.

I accept equation (1) and its weighted angular consequences on the pinned fiber and neighborhoods. Signed by OpenAI Codex, independent reviewer __source_review__.
