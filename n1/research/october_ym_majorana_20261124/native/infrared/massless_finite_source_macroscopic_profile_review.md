# Independent check of finite original sources in the macroscopic profile law

For [the complete source theorem](massless_finite_source_macroscopic_profile.md), on the continuum right singular subspace below $b$ the identity $u=L^{-1}(\not D+2B^\dagger B)u$ implies

$$
 (1-b\|L^{-1}\|)\|u\|\le2\|L^{-1}\|\|B^\dagger\|\|Bu\|.
$$

Thus its image under $B$ retains dimension $n(b)$. The stated identity for $D_{\rm site}Bu$ maps that image with operator norm at most $Cb$. The lower-left block in the bordered Pfaffian has just $r$ rows, so its nullspace within the image has dimension at least $(n(b)-r)_+$. On its embedding with zero external coordinates the upper-right and contact blocks vanish from the action of the bordered matrix. The singular-value min–max principle bounds at least that many singular values by $Cb$, regardless of the choice and linear dependence of the rows. All remaining singular values are uniformly bounded using the exact [continuum bordered formula](../../../../gluino_source_mass_endpoint.md) with the full output operator norm of $F_N/M_N$ at most one; taking any subset of its rows preserves this norm. Taking the determinant modulus to power $1/2$ gives the exponent $(n(b)-r)_+/2$. Exterior multilinearity restores $M_N^r$ also for contact terms, which pair two rows. The squared, weighted sum over exterior basis subsets has row factor

$$
\sum_{\substack{I\subseteq\{1,\ldots,h_N\}\\\text{exterior basis subsets}}}
     (tM_N^2)^{|I|}=(1+tM_N^2)^{h_N}.
$$

Replacing $r$ by $h_N$ in the small factor is an upper estimate for $Cb<1$. These checks give (2), with no dimension-dependent factor from a Hilbert–Schmidt estimate.

On a bounded action sublevel at a nonzero weak charge target, [the boundary-rank result](physical_index_boundary_rank_review.md) at $b=N^{-A}$ forces a fixed positive multiple of $Q_N$ singular values for each fixed $A$. The losses $h_N=o(Q_N)$ and $g_N^2 h_N\log(1+tM_N^2)=o(Q_N)$ leave a suppression exponent on the stated scale growing linearly with $A$. Unrestricted Haar bounds with a fixed positive action fraction give exponential tightness and logarithmic equivalence of the whole norm integral and the original vacuum partition. To retain the full energy cost, this action fraction may tend to zero after the cutoff limit at fixed neighborhood. The reverse comparison is the pointwise empty coefficient $\|P_U\|_t\ge\mathcal W(\not D)$. It implies the open lower for the complete positive norm from the [source-free vacuum lower](massless_vacuum_macroscopic_profile_review.md). For a particular coefficient the pointwise extraction costs at most $t^{-|I|/2}$ and proves the vacuum-normalized upper, including bounded gauge spectators. The claimed lower is confined to the complete norm. The resulting ratio estimate is at speed $Q_N/g_N^2$.
