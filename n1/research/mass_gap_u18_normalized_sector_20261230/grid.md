# Signed magnetic measurements and the mixed tests

## Ordinary subtraction on the magnetic torus

In [`cleared`](Cleared.lean), $f,g$ are the two ordinary insertions and $v,w$ the corresponding magnetic insertions. The two undivided integrals `integralA` and `integralP` have vacuum values `zA` and `zP`. Expand both ordinary subtractions in the indicated order.

$$
\begin{aligned}
\texttt{cleared}(f,g,v,w)
={}&\texttt{zA}^2\,\texttt{integralP}(vw)\\
&-\texttt{zA}\,\texttt{integralA}(g)\,\texttt{integralP}(v)\\
&-\texttt{zA}\,\texttt{integralA}(f)\,\texttt{integralP}(w)\\
&+\texttt{integralA}(f)\,\texttt{integralA}(g)\,\texttt{zP}.
\end{aligned}
$$

[`gridA` and `gridP`](GridPair.lean) use their original spacings, centers and $a^4$ weights, with coefficient one. Their `gridPair` and `gridVac` are entire in the bare coupling. For nonnegative real bare coupling `gridVac` is real and strictly positive. With the original scalar `X.Z` on both grids, [`grid_ratio`](GridPair.lean) gives

$$
\texttt{X.Z}^2\,
\frac{\operatorname{Re}\texttt{gridPair}}{\operatorname{Re}\texttt{gridVac}}
=\frac{\operatorname{Re}\texttt{pairInt}}{\operatorname{Re}\texttt{Magnetic.vacuum}},
\qquad
\texttt{gridVac}=\texttt{zA}^2\,\texttt{zP}.
$$

## The remaining real estimate

[`GridWindows`](GridWindow.lean) requires $d,C>0$ independent of the two cutoffs. For every lower period index $m$, choose a finite set of period indices $J$ above or equal to $m$. At every sufficiently large cutoff $N$ choose a nonempty finite set $L$ of pairs of period and coupling in $J$ times the cut interval. Each term below is evaluated at its own pair and at $N$.

$$
d\sum_{\substack{t\in L\\\text{samples}}}
\operatorname{Re}\texttt{denominator}(t)
\le
\sum_{\substack{t\in L\\\text{samples}}}
\texttt{G.Z}(t)^2\,\operatorname{Re}\texttt{numerator}(t).
$$

On the whole cut interval for those periods, `G.Z` must be differentiable and the absolute value of [`Grids.variation`](GridReading.lean) at most $C$ times the square of the real denominator. This retains the derivative of the normalization and the derivative of the vacuum. It needs no complex zero-free disk.

If all readings were below $d$, summing the strict inequalities with positive denominators would contradict the displayed bound. The selected reading has derivative bounded by $C$. It stays above or equal to $d/2$ within distance $(d/2)/C$ inside the interval. [`real_choice`](RealChoice.lean) keeps a closed subinterval of positive length and a common first cutoff sequence. [`Grids.agrees`](GridMatch.lean) requires the same profiles and auxiliary size, and eventually $\texttt{X.Z}^2\ge q\,\texttt{G.Z}^2$ along the restrictions for some $q>0$. Thus the magnetic ratio is bounded below by $qd/2$ there.

## Source tests

In [`SourceRank`](SourceRank.lean) the target matrix $A$ has nonzero determinant. For every accuracy one chooses the labels and ordered test pairs before the cofinal periods and cutoffs. [`source_error`](SourceMoment.lean) uses an undifferentiated column label and differentiates the second test in time. [`pair_by_parts`](Differentiated.lean) gives a minus sign on the two-point function. [`four_by_parts`](Differentiated.lean) gives a plus sign for the reflected four-point function. The limit of each error is nonnegative by the mixed variance bound. Thus a single upper estimate on the sum over all matrix entries controls every limiting entry. No positivity of individual finite-spacing errors is used.

[`grid_reduction`](GridSupply.lean) assumes `Energy.Lattices`, the interval and positivity conditions, `Prices`, `GridWindows`, and `GridSupply` almost everywhere. The latter still requires [`FixedWords`](FixedWords.lean), the cell estimates, [`Estimates`](Construction.lean) including the mixed tests, and the grid agreement on further restrictions. It gives `SelectedOn` on a nondegenerate subinterval and `FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final`. Neither the signed estimate nor the interacting source tests have been proved uniformly here.
