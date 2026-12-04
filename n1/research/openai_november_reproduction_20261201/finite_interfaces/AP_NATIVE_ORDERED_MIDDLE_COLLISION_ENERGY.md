# Native ordered partner strip: inverse-cubic middle-energy remainder

Continue AP_NATIVE_TWO_PARTNER_COLLISION_GRAM. Use the original positive AP transfer \(H\ge0\), \(Z=\operatorname{Tr}e^{-TH}\), Hermitian \(W=2B/a\), coherent chronological order, with endpoint origins \(s\) in a fixed interior satisfying \(s\ge\sigma>0,\ T/2-s-\varepsilon\ge\sigma\). Let \(P=1_{[0,\Lambda_0]}(H)\) compress **both** outside legs and \(Q=1_{[\Lambda,\infty)}(H)\), \(\Lambda>\Lambda_0\), select an intermediate sector. The omitted external legs still require the actual endpoint bound of the preceding note. There is no removal of any middle states from the original word: this decomposes its exact middle sum.

On \(P\mathscr H\), write \(H_P=PHP\), and let \(d=ra\) run over the original strictly ordered clocks \(0<ra<\varepsilon\). Define positive operators
\[
 K_d=P WQe^{-dH}QWP,\qquad C_j=a\sum_d d^j K_d\quad(j=0,1,2).
\]
For a \(C^2\) smear on this rectangle, let \(f_0(s)=f(s,0)\) and \(f_1(s)=\partial_d f(s,0)\). Its exact high-middle, endpoint-compressed reflected vector is
\[
 Z^{-1/2}a\sum_s e^{-(T/2-s)H_P}
      \left[a\sum_d f(s,d)e^{dH_P} K_d\right] e^{-sH_P}.
\]
In the square brackets the exact first two analytic contact moments are
\[
 f_0(s)C_0+f_1(s)C_1+f_0(s)H_PC_1.
\]
The last factor is on the *earlier displayed left* of \(C_1\); \(H_PC_1\) need not be Hermitian or commute with \(C_1\). It is a chronological transport contribution, not a new independently chosen contact sign. These spectral moments are not shown to be local Wilson counterterms. A physically acceptable candidate must approximate their combined reflected response with declared native operator contacts, using the preceding joint Gram test if helpful.

## Reflected-norm error in one positive weighted form

Put \(F_j=\sup|\partial_d^j f|\), \(J=a\#\{s\}\), and \(C_2^\sigma=e^{-\sigma H_P}C_2e^{-\sigma H_P}\). After subtracting exactly the displayed moments, the norm of the full reflected vector is bounded by
\[
 \frac{2J}{\sqrt{Z}}\|C_2^\sigma\|_{HS}
 \left[\frac{F_2}{2}
       +e^{\varepsilon\Lambda_0}(\Lambda_0 F_1+\Lambda_0^2F_0/2)\right].
\]
The constant 2 also covers complex smears. To prove, use the exact scalar-operator decomposition
\[
 f e^{dH_P}-f_0-d(f_1+f_0H_P)
 =(f-f_0-d f_1)I+(f-f_0)(e^{dH_P}-I)+f_0(e^{dH_P}-I-dH_P).
\]
If scalar real coefficients in a sum of \(K_d\) have modulus bounded by \(b d^2\), the buffer-conjugated sum lies between \(\pm b C_2^\sigma\), hence its Hilbert–Schmidt norm is at most \(b\|C_2^\sigma\|_{HS}\) by the contraction factorization through \((C_2^\sigma)^{1/2}\) and Schatten Hölder. Split complex coefficients into real and imaginary parts. Expand the two exponential remainders by their absolutely convergent series, move their commuting \(H_P^n\) outside each buffered moment (on the left), and sum \( \sum_{n\ge1}\Lambda_0^n\varepsilon^{n-1}/n!\le \Lambda_0 e^{\varepsilon\Lambda_0}\), and \( \sum_{n\ge2}\Lambda_0^n\varepsilon^{n-2}/n!\le(\Lambda_0^2/2)e^{\varepsilon\Lambda_0}\). Remaining exterior factors after each common \(\sigma\) buffer are contractions. No absolute summation of individual intermediate amplitude paths is needed.

The uniform positive form comparison is
\[
 0\preceq C_2^\sigma
 \preceq 32\,e^{-\sigma H_P}P W Q H^{-3}Q W P e^{-\sigma H_P}.
\]
Indeed the infinite geometric second moment is \(a^3q(1+q)/(1-q)^3\) with \(q=e^{-aE}\). For \(x=aE\le1\), \(1-e^{-x}\ge x/2\) gives the constant 16 after multiplying by \(E^3\); for \(x\ge1\), use \(1-e^{-x}\ge1/2\), \(1+e^{-x}\le2\) and \(x^3 e^{-x}\le27e^{-3}<2\) to get 32. The estimate is uniform even in \(aE\gg1\), and truncated moments are no larger. It is a physical AP double-mark target rather than a bare-operator norm requirement: for example a uniform bound on the same normalized Hilbert–Schmidt form with \(H^{-3+\eta}\), \(\eta>0\), gives tail \(O(\Lambda^{-\eta})\) for this remainder. No claim such a bound is already satisfied. Monotonicity of Hilbert–Schmidt norms for positive forms follows by spectral monotonicity, or the same Schatten factorization.

## The complementary bounded middle is a separate control

For fixed \(\Lambda,\Lambda_0,T\) and bounded original \(A\), the complementary intermediate band below \(\Lambda\) contributes \(O(\varepsilon)\) uniformly at small \(a\), with constants allowed to depend on the two energy cutoffs. Indeed restrict to the union energy band \([0,\max(\Lambda,\Lambda_0)]\), where the partner comparison is the multiplier \(\pm (2i/a)\tanh(a\,\mathrm{ad}_H/2)\) applied to the compressed \(A\). The actual sign is irrelevant here. Its convergent operator-norm power series gives a bound \(C\max(\Lambda,\Lambda_0)\|A\|\) for \(a\max(\Lambda,\Lambda_0)\le1/2\), using \(\|\mathrm{ad}_H\|\le2\max(\Lambda,\Lambda_0)\). Endpoint exponentials converting the pair to a Heisenberg word cost only a constant on \(P\), and \(\|Z^{-1/2}e^{-TH/2}P\|_{HS}\le1\). Thus the number of summed midpoint pairs with weights \(a^2\) gives the strip factor. If the original operator norm is not uniform, replace this step by an actual bounded-band reflected norm estimate, not by the high-energy argument.

This reduces a prospective sewing estimate to three independently checkable parts: true endpoint tails, locality/accuracy of the three displayed high-sector moment responses, and a tail bound on the middle inverse-cubic form. It does not assert locality, critical tuning, or any interacting Wilson subtraction. The attached replay passed 3,900 exact checks. It checks the exact ordered expansion with noncommuting endpoint operator and its positive moment domination on rational thermal models.
