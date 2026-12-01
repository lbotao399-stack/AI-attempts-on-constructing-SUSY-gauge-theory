# Independent review of adjoint reconstruction on a fixed time orbit

Wilson–Majorana B08.3, Issue 149. Distinct Codex AI review for Li Botao. I checked the signs against worker source `375d6163f41b28920b69e719b300b5aaa38eb3a5`, checked minimality of the chosen origins, and independently reconstructed the original Ward determinants. [Worker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward.cpp) · [Projected readout](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/projected_planes.hpp)

**Fixed-field reversal.** Let $s$ be the source time, $0<u<N$ the positive lifted separation, and $\sigma$ the external temporal spin. Write $S(t,s)$ for the block of the inverse real-mass Wilson matrix on the antiperiodic temporal cover. Hermitian Euclidean gamma matrices, adjoint link and reverse-link pairs, and the real seam sign in both hopping directions give $D_m^\dagger=\gamma_5D_m\gamma_5$. Hence
$$
 S(s+N,s+u)=-S(s,s+u)
            =-\gamma_5S(s+u,s)^\dagger\gamma_5 .
$$
The first minus sign compares the two positive lifted separations $u,N-u$. It persists when the periodically translated gauge field is stored with the fermion seam at the origin of each solve.

Every electric or magnetic clover blade is a real coefficient times $\gamma_\mu\gamma_\nu$ with $\mu\ne\nu$. Each commutes with $\gamma_5$, and the two blade signs under adjunction multiply to $+1$. Conjugation by $\gamma_5$ exchanges the two temporal spin projectors. The worker's external multiplier is $-\sigma$, so its sign change cancels the single antiperiodic minus. Exchanging the two spatial sums preserves their combined normalization $N^{-3}$. Cyclicity of the remaining spin trace yields the ordered identity
$$
 G_{s,\sigma,XY}(u)
  =\overline{G_{s+u,-\sigma,YX}(N-u)},
 \qquad 0<u<N .
$$
Here the second origin is reduced modulo $N$ and $X,Y$ label the electric or magnetic sink and source. Both evaluations use the same translated gauge orbit. An imaginary interval $[a,b]$ becomes $[-b,-a]$ in this comparison. The contact at $u=0$ has a different lift.

**Minimum number of direct origins.** For $N=3t$, $t\ge2$, a missed origin $s$ and its target $s+u$ cannot both be omitted for $u=t-1,t,t+1$. Indeed reversal gives a two-element orbit of ordered readings. If both ends are missing the corresponding contribution to the mean is undetermined by this identity. The triple $r,r+t,r+2t$ allows at most one omission per residue $r$ modulo $t$. Suppose all $t$ residues have an omission. From one omitted residue to the next, the three possible differences modulo $3t$ are $1,1+t,1-t$. The latter two are forbidden. After traversing all $t$ residues the lifted differences therefore sum to $t$, although a closed traversal has sum zero modulo $3t$. This excludes $t$ omissions. Omitting $t-1$ consecutive origins works, since their nonzero ordinary differences have absolute value at most $t-2$. In fact every optimal omitted set has this form, because after the one unoccupied residue every consecutive pair of occupied residues must lift to neighboring sites.

Thus $2t+1$ direct origins are necessary and sufficient when each direct origin supplies all required forward and complementary lags and reversal is the only reconstruction identity. At $N=48$ take $0,\dots,32$ and omit $33,\dots,47$. An independent integer dynamic program selecting zero or one of each triple reproduced the maximum $t-1$ for $2\le t\le64$.

**Archive and Ward determinant.** For the two period-48 fields, I parsed 132 records at the exact masses $m=\pm1/2592$ in archive SHA-256 `d3b48e78d2a012382c95ac455ba7d98fffa9304deee722bb5f96f34fbf02ff7f`. The 4,608 ordered entries at separations $15,16,17$ comprise 1,440 direct only, 1,440 reversed only and 1,728 available both ways. At each of the three lags all 576 pairs of complex enclosures intersect after adjunction. The earlier all-lag pilot independently gave 2,048 overlapping ordered pairs from origins $0,\dots,8$ (cold) and $0,\dots,7$ (hot).

I intersected the available enclosures, averaged the ordered entries over all 48 origins, and reconstructed each of the original three two-component rows. For the equal mixture I first averaged the cold and hot rows. The numerator is minus the determinant of rows 2 and 1, and the denominator is the determinant of rows 0 and 1, with zero-based worker row indices. The table gives outward integer intervals after multiplication by the indicated power of ten. Both Ward quantities use the one-history vacuum normalization $Z$ of the indicated law. [Original determinant replay](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/replay_plane_orbit.py)

| $2592m$ | Hot weight | $10^{12}G_{+,EE}(17)$ | $10^{18}P/Z^2$ | $10^{18}\widehat\delta/Z^2$ |
|---:|---:|---:|---:|---:|
| $-1$ | $0$ | $[-3668,-3664]$ | $[1031,1035]$ | $[1951,1956]$ |
| $-1$ | $1/2$ | $[-2975,-2971]$ | $[-117,-111]$ | $[-11887,-11879]$ |
| $-1$ | $1$ | $[-2281,-2278]$ | $[4587,4600]$ | $[-54907,-54887]$ |
| $+1$ | $0$ | $[-3599,-3596]$ | $[1013,1016]$ | $[1889,1894]$ |
| $+1$ | $1/2$ | $[-2921,-2918]$ | $[-151,-145]$ | $[-11662,-11654]$ |
| $+1$ | $1$ | $[-2244,-2240]$ | $[4441,4454]$ | $[-53819,-53800]$ |

The electric diagonal is affine in the hot weight and thus negative for every mixture at each endpoint. Each Ward determinant is quadratic in that weight, since the two histories are averaged independently. The signs in the table force exactly two simple numerator zeros and one simple denominator zero in $(0,1)$ at each fixed endpoint mass. These zeros vary the mixture of two translation orbits. The required unrestricted critical-mass Ward control remains open.
