# A complete translation orbit without a Ward mass in the cap

Wilson–Majorana B08.3, issue 149, at the original separation $t=N/3$, $N=36$, $\beta=4\log36$. Use the measured field and original clovers of the [four-translation certificate](center_root.md). In each independent history condition on the open adjoint neighborhood of the **entire** spacetime translation and gauge orbit, of fundamental quaternion chord radius $2^{-76}$ before projection. Include all fundamental center lifts. For every $|2592m|\le1$ write $P$ and $\widehat\delta$ for the raw ordered numerator and denominator, and $Z_N$ for the positive one-history partition function on this event. The normalized products and their ratio obey

$$
-916\cdot10^{-18}<P/Z_N^2<-890\cdot10^{-18},\qquad
-2601\cdot10^{-18}<\widehat\delta/Z_N^2<-2573\cdot10^{-18},\qquad
\frac{17}{50}<\frac{P}{\widehat\delta}<\frac9{25}.
$$

The neighborhood contains a product of open link balls, hence has positive Haar measure. The [spatial gap](spatial_gap.md) and the $8\cdot2^{-76}$ operator perturbation bound give strict accretivity everywhere on it. The original Pfaffian is positive there by continuation from positive mass. Translation of the spinor includes the sign from carrying the antiperiodic seam through the origin.

**Translation average.** The conditional vacuum law is invariant under every spatial and temporal translation. In the expectation of each original point-source row we may therefore replace it by its full spacetime average. For any adjoint field in the neighborhood choose one nearby gauge transform of a translated representative. For each time origin average the source over all spatial translations. The matched-field estimates of the [open-tube calculation](../reviews/measured_tube.md) change this spatial row by at most $2^{34}2^{-76}+2^{-53}<2^{-40}$ after center integration, uniformly over the chosen nearby field. Averaging over all time origins restores precisely the complete representative orbit, independently of the choice of nearby translate. This proof also covers overlapping translated neighborhoods and any further integrable translation-invariant nonnegative weight on the adjoint field with positive normalization.

**Complete October observations of class bits.** On each history one may additionally prescribe any word of the edge-disjoint terminal plaquette class bits in the [October likelihood theorem](../reviews/october_class_bits.md), at its stated frequency and stiffness. For a word of length $K$ its likelihood divided by $2^{-K}$ differs from one by at most $\epsilon=2^{-53}36^{-316}$ on every fundamental input. The absolute point-source projection is at most $576(1600)36^{3/2}$ on the neighborhood, including the nonflat center lifts. Reweighting its normalized mean by the likelihood changes it by at most $2\epsilon\,576(1600)36^{3/2}/(1-\epsilon)<2^{-50}$. This step uses the original point probe. The two histories may have different observations. In that case the product of their two positive one-history normalizers replaces $Z_N^2$ in the bounds.

**Mass enclosure.** The [archive](complete_cold36.xz) contains all 36 untranslated-digest-matched records of the cold eight-sweep field, seed 16000320. Each record carries the degree-six contractions and the residual bounds of the original mass-dependent inverse. Average the coefficient intervals within each degree first, then average their norm error bounds. Evaluate the resulting polynomial by interval Horner evaluation on the 32 closed cells of width $1/16$ in $2592m$. Enlarge every individual one-history projection by $2^{-40}+2^{-50}$ before taking the two ordered products. Rational arithmetic gives the three displayed bounds.

```sh
python3 -B replay_complete_curve.py complete_cold36.xz center_field36.txt
```

The complete orbit and the four selected times give different mass dependences on the same measured gauge field. A positive contribution to the upper-side physical numerator must come from outside this restricted pair event. The physical probability of the event and the sign of the unrestricted sum remain open.
