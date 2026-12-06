# Native Polyakov endpoint density in one thermal refresh time

The fixed-size event-local refresh needs only a bounded conditional endpoint density, not total variation at the target event width. Keep the true conditional product references after actual one-link hard absorption and the actual fixed links between refresh sites. Let each refreshed law \(p_i\) have Fisher \(I_i\le I_*\) on round \(SU(2)\), and put \(B=1+I_*\). There is **no \(\log B\) factor** in the required fixed refresh count for the event bound: \(K\asymp B\) suffices, uniformly in the active positions, intermediate fixed group elements and possibly noncentral reference factors.

## All-spin estimate instead of using one gap for every spin

In the native spin-\(j/2\) representation let \(d_j=j+1\), \(\lambda_j=j(j+2)\). [The original noncentral Fisher bound](B085_AP_NONCENTRAL_FISHER_MIXING.md) gives, for \(j\ge1\),
\[
 \|A_{ij}\|\le\exp[-c\min(\lambda_j/B,1)],
 \qquad
 \|A_{ij}\|\le \min(1,C\sqrt{B}/\sqrt{\lambda_j}).
\]
Combine the first bound on \(K-4\) actual refreshed factors and the second on four reserves. The intervening fixed elements give only unitary multipliers, at their original positions. The density \(p_{\rm end}\) of the entire ordered product therefore satisfies
\[
 \|p_{\rm end}-1\|_\infty
 \le \sum_{j\ge1} d_j^2
    e^{-c(K-4)\min(\lambda_j/B,1)}
    \min(1,C\sqrt B/\sqrt{\lambda_j})^4 .
\]
Absolute convergence follows from \(j^{-4}\) times the \(O(j^2)\) inversion cost, uniformly for each fixed parameter. This is the continuous density of the actual refreshed product by Peter–Weyl uniqueness, even though the physical pre-refresh link distribution is not asserted to be a product.

For \(K\ge8\) write \(u=(K-4)/B\). In the low band \(\lambda_j\le B\), the sum is at most \(C\sum_{j\ge1}j^2 e^{-c u j^2}\), bounded by \(C u^{-3/2}\) for \(u\le1\), or \(C e^{-c' u}\) for \(u\ge1\). These follow by dyadic shell comparison and, in the second regime, splitting off half the exponent at \(j=1\). The high band is at most \(C B^{3/2}e^{-c(K-4)}\): sum the polynomial envelope using \(j\le C'\sqrt B\) and the inverse-square remainder for the tail. In particular
\[
 \begin{cases}
 \|p_{\rm end}\|_\infty\le C[1+(B/(K-4))^{3/2}],&8\le K\le4+B,\\
 \|p_{\rm end}-1\|_\infty\le C e^{-c'(K-4)/B},&K\ge4+B.
 \end{cases}
\]
In the second line absorb \(B^{3/2}e^{-c(K-4)/2}\) into an absolute constant whenever \(K-4\ge B\). Thus \(K=\lceil C_0 B\rceil+8\) gives a uniform bound and even a uniform strictly positive Haar minorization for sufficiently large constant \(C_0\).

## Native event-local scale and its limitation

For the slab \(|\operatorname{Tr}(P)/2|\le d\), Haar mass is \(O(d)\). The single-column bound holds for every realized subset of exactly \(K\) eligible links and every fixed original conditional complement, hence also for the uniform subset average \(T_c\). Taking products on disjoint columns gives the partial smoothing needed by the original event-local theorem. With the just-proved physical cap Fisher \(I_*=O(\beta)\), choose \(K=O(\beta)\). The still-open literal mixed energies now need
\[
                 M_J=O(d^{|J|}\beta^{-|J|}),
\]
with no artificial \(\log^{-|J|}\beta\); at \(d\asymp\beta^{-1/2}\) this is \(O(\beta^{-3|J|/2})\). The full hard-only variation similarly costs \(K\eta\), with the same original \(\eta\) and \(\rho\). This fixed-size estimate neither asserts a full joint TV error at width \(d^4\) nor supplies the actual signed/absolute source or shell energy. In particular choosing a smaller \(K\) for an event still requires enough actual admissible caps; this argument changes no source or denominator.

The \(B\) scale is necessary for a uniform statement allowing arbitrary deterministic factors. Take a fixed smooth radial square bump scaled to radius \(B^{-1/2}\), so \(I=O(B)\), and \(K\) identical independent link draws. In quaternion coordinates each mean is the scalar \(\alpha=1-O(B^{-1})\). The product has expected squared chord to identity \(2(1-\alpha^K)\le CK/B\). If \(K=o(B)\), put one deterministic unit quaternion of trace zero among the links: by centrality its position does not affect the law, and an \(O(\sqrt{K/B})\)-width trace slab about zero then captures a fixed positive probability by Markov. Thus an arbitrary uniform \(Cd\) slab bound fails at subthermal refresh times. This localization example concerns the admissible reference class, not the full native physical law.

Exact companion replays 70,890 checks for the high-tail split, low-band comparison and quaternion product moments. No score is claimed.
