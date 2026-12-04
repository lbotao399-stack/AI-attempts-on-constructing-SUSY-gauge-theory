# 3.5% and 4% early-current tests on the original signed Ward numerator

At the same \(N=90,m=-1/2592\) and early norm \(D\) at physical clock 11 as in [the nine-clock test](ward_clock_strip.md), the four original derivatives may use **different** linear combinations of earlier clocks. Use the coefficient tables in the [exact replay](check_ward_row_adapted_slopes.py). Their union is \(13,14,15,16,17,18,21,24,25,27,28\), and uses undifferentiated rows only through clock 29. Each table applies to one of \((\partial T_1,\partial T_2,\partial S_1,\partial S_2)/D\), in that order. Assume the physical early norm is strictly positive. The compact reference uses its own same-defined \(D\).

**Conditional certificate.** For each row and each of its nonzero coefficient clocks, suppose its true signed-vacuum-normalized derivative divided by the physical early \(D\) differs from the compact derivative by at most \(7/200\) times that compact derivative's absolute value. Then the original ordered Ward numerator obeys
\[
 -1.064\cdot10^{-8}
 < \frac{P(30)}{Z_N^2D^2} < -3.98\cdot10^{-10}.
\]
The stated right bound follows from an actual directed upper enclosure about \(-3.9848913377434\cdot10^{-10}\). The earlier shared-coefficient test covered a \(2\%\) tube on nine clocks. These row-adapted tables buy a \(3.5\%\) relative tube with two additional clock settings; they leave the latest required reading unchanged. A second table, on the same union of eleven settings, accepts \(4\%\) with a smaller certified margin: \(-1.13\cdot10^{-8}<P(30)/(Z_N^2D^2)<-1.65\cdot10^{-11}\). The two tables use different subsets of the settings for individual rows. This is a trade, not a claim to strictly dominate the earlier input set. The interacting tube on genuine weighted histories is unproved.

**Proof and arithmetic.** For row \(i\) and its rational coefficients \(a_{ij}\), apply the signed midpoint Gram representation with the original early \(D\). In the variable \(q=e^{-|E|}\), subtract the earlier kernels from the target kernel. The resulting residual is \(p_i(q)/(1+q^{68})\), where \(p_i\) is an explicit polynomial of degree at most 68, including the corresponding forward/backward clock parity and the factor \((1-q^2)/2\). The positive early thermal weights and the original Gram mark constants \(1/2,1/2,13/8,13/8\) bound each target error by its constant times the residual sup norm. No compact row or estimate normalized by the bare vacuum replaces a physical input.

On every exact dyadic Bernstein subdivision write the coefficients of \(p_i\) and \(1+q^{68}\) as \(b_k,d_k\). Since \(d_k>0\) there,
\[
 \left|\frac{p_i(q)}{1+q^{68}}\right|\le \max_k\frac{|b_k|}{d_k}.
\]
This uses the actual denominator instead of the coarser \(1+q^{68}\ge1\). The four outward upper residuals are \(6.5523\cdot10^{-5},1.1990\cdot10^{-6},4.9406\cdot10^{-7},9.7886\cdot10^{-7}\). Add the conditional input-price term \(\epsilon\sum_j |a_{ij}r^{\rm compact}_{ij}|\), where \(\epsilon=7/200\) or \(1/25\), separately, retaining each sign in the center. Finally multiply the resulting intervals in the original order \(\partial T_1\partial S_2-\partial T_2\partial S_1\). Tables were proposed with a finite-grid weighted approximation, but the replay validates the residual globally with rational Bernstein subdivision and certifies the full compact momentum reference and products with 256-bit Arb. No finite sample grid is the evidence for the claimed sign. Both AP images and the compact harmonic term remain. No physical sign or score is claimed without the new interacting input.
