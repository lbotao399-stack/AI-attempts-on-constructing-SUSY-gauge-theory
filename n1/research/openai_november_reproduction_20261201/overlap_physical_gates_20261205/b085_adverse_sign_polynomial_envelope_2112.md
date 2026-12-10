# B08.5: local polynomial certificate for one adverse sign

Dec 10 21:12 UTC. Deterministic certificate, original physical source
kept. This supplements the 20:42 same-field hard inverse brackets;
it does not bound source occurrence under the native measure.

Let A be the Hermitian physical overlap anchor divided by a known
norm cap so its spectrum lies in [-1,1]. Let 0<v<=1/2 and eps<=1/8.
There is a nonnegative real polynomial q of degree
O(v^{-1} log(1/eps)) with

    q(x) >= 1_{x<=-v}/|x|               for every x in [-1,1],
    q(x) <= C eps/v                    when x>=-v/2,
    q(x) <= C/|x| + C eps/v            when x< -v/2.

For physical scale A_phys=L A, multiply the resulting operator
envelope by L^{-1}. For an original true source W this supplies a
Loewner upper bound
W* 1_{A<=-v}|A|^{-1} W <= W* q(A) W.
The positive-sign version replaces x by -x. With a form anchor
M_actual >= alpha I in the weighted negative hard coordinates,
the one-sided physical hard penalty from the 20:42 note is then at
most alpha^{-1} times the appropriate anchor polynomial form.
The form assumption is explicit; small hard cross block is not
required by that note.

Construction. For j from 0 through the largest integer with
t_j=2^j v <=1, consider the band in y=-x from t_j to min(2t_j,1).
Let J_j be its enlargement by t_j/8 on both ends (intersect
[-1,1]), and K_j the enlargement by t_j/4. Lift the indicator of
J_j to the even periodic function of theta with y=-cos(theta).
Convolve with the normalized nonnegative Fejer kernel of degree
m_j=ceil(C/t_j). The resulting even trigonometric polynomial is a
polynomial b_j(x) in cos(theta)=x with 0<=b_j<=1. The bound
|cos(theta)-cos(phi)| <= circle distance implies distance at least
t_j/8 to the wrong side for points inside the original band or
outside K_j. The normalized Fejer tail is <=C/(m_j t_j); with
absolute C large enough it is <=1/8, hence b_j>=7/8 on the band
and b_j<=1/8 outside K_j. Endpoints at y=1 are not gaps:
the indicator is defined after intersection and need not vanish
past an endpoint that cosine cannot cross.

Take odd n>=C log(1/eps), and let B_n(s) be the polynomial for a
majority of n independent Bernoulli(s) outcomes. It maps [0,1]
to [0,1], is >=1-eps for s>=7/8 and <=eps for s<=1/8 (binomial
tail). Define
    q(x) = sum_j B_n(b_j(x)) / ((1-eps) t_j).

Any point with y>=v lies in at least one original band, with
1/t_j>=1/y. At y<=v/2 all terms are from outside K_j and their
geometric total is <=C eps/v. At y>v/2, any K_j containing it has
(3/4)t_j <= y <= (9/4)t_j; only a bounded number of bands occur,
and their sum is O(1/y). Remaining leakage is C eps/v. The degree
equals the maximal degree, not a sum over all bands.

For a certified finite-range approximation A_loc to the actual
overlap anchor, a polynomial of this degree can be evaluated on
a finite patch whose radius is its degree times the range plus
the support radius of W. The replacement error must be paid.
One stable quantitative route uses Chebyshev coefficients
q(x)=sum a_k T_k(x), with |a_k|<=2||q||_infty for k>=1.
For Hermitian contractions A and A_loc, telescoping the Chebyshev
recurrence gives ||T_k(A)-T_k(A_loc)||<=k²||A-A_loc|| (via the
inhomogeneous recurrence with second-kind polynomials bounded by
j+1 on a contraction). Thus
||q(A)-q(A_loc)||<=C degree(q)^3 v^{-1} ||A-A_loc||.
This is not an assertion of finite propagation of the exact
overlap sign. Use a certified contraction approximation and
charge the resulting error before using the source certificate.

New capture relative to the two-sided soft smoothing:
leakage on the entire opposite sign and at y<=v/2 is uniformly
O(eps/v), while each genuine adverse sign magnitude is retained
with its inverse weight. The bound is deterministic and never
scores by itself. Needed next: actual localized physical W norms,
diagonal form coercivity and the original conditional law of
patches where the adverse sign expectation is small.
