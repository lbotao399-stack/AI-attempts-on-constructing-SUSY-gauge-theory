# Exact finite separated χ circle

Take the same four-link noncommuting exterior as the three-node certificate,
N=4, separation 1, m=1, and vary only the temporal link at the origin on
the quaternion circle U(theta)=(cos(theta), sin(theta), 0, 0).
The observed function is the original bare clover χ trace multiplied by
the oriented Pfaffian ratio to the same exterior and U=1.
In the positive-mass connected family the Hermitian part is positive, so
there is no Pfaffian zero along the chosen orientation homotopy. Each
node's determinant ratio is a positive rational square; every small solve
has exactly zero residual, with 256/256 free impulse residuals exact.

The direction update has rank ≤12 (two blocks each of color rank at most
three times spin rank two), including after taking Pfaffian minors.
Expansion by varying skew entries stops at exterior power six; entries
have degree at most two on the circle. A conservative degree bound counts
three each from the two clover factors, giving 18. Stereographic t times
the denominator (1+t²)^18 realizes a numerator of degree at most 36.
Thus 37 distinct rational parameters are unisolvent. Independent three
held-outs agree exactly in stereographic and Fourier bases. The actual
circle degree is 6. The constant coefficient, i.e. normalized Haar on
this circle, is the rational in the receipt, approximately
0.02365897933109494.

Replay in a scratch directory containing these two scripts and
`ward_n4_chi_exact.py`, with the three native dependencies pinned
in the preceding exact-node certificate at upstream
`9862aa2a5fe6493ebf35960501100dab6570dc5f`. Use NumPy, SciPy and SymPy.
Set `OPENBLAS_NUM_THREADS=1` and run four parallel processes with
`python -W error -B ward_n4_full_circle.py sample k 4` for k=0,1,2,3,
then `python -W error -B ward_n4_full_circle.py combine 4`.
Independent replay with pristine upstream blobs took about 107 seconds,
and matched all scientific fields of the worker's output exactly,
including 40 rows and all coefficients.

Not an SU(2) Haar average: the circle has zero full Haar measure. The
receipt also does not include Wilson gauge weighting, other link
integration, the two-replica Ward observable, a tuned negative mass,
or a proof of the B08 threshold. No score change.
