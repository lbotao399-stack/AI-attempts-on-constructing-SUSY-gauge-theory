# Opposite Ward signs with identical ordered local plaquette windows

Use the periodic Cartan construction, positive charged gap at a nonexceptional direction-three toron, and original Clifford contractions of [the equal-action orbit proof](ward_matched_flux_orbits.md). Keep its unit magnetic \(12\)-flux, mass conventions, \(t=N/3\), AP seam, and independent translation average for each marked history. Let \(d=\lfloor t/3\rfloor\) and choose any integer \(1\le k\le d-2\). Write \(\theta=2\pi/N^2\), \(B=2\sin\theta\). At the four electric pulse starts \(0,d,2d,t\), use \(k\) consecutive time bonds at angles \(\theta\) times signs \((+,-,-,+)\) in field A and \((+,+,-,-)\) in field B; all other electric plaquettes have zero angle. Each has zero total electric angle, so the direction-one temporal primitive is periodic. The sum of the Wilson plaquette defects is the same,
\[
(N^4+4kN^3)(1-\cos\theta)<4\pi^2,
\]
and their oriented Pfaffians are positive at both negative masses \(m=-1/2,-1/2592\), by the unchanged charged-direction gap and neutral thermal argument.

## Matched gauge windows

The minimum gap of empty bonds between the pulses, including across the cyclic seam, is \(d-k\). Any cyclic ordered window of length at most \(d-k+1\) therefore touches at most one pulse. The number of occurrences of every nonzero window depends only on the width and the number of pulses of each sign: count the possible start offsets relative to that pulse. The remaining all-zero window count agrees because the total number of windows agrees. Thus the full multiset of ordered local plaquette windows is identical.

On a fixed contractible box of that temporal plaquette width, the same abelian plaquette data imply equality of the restricted link fields up to a local gauge transformation. Consequently every gauge-invariant gauge-only observable on such a box has the same translation average on the two representatives. This statement includes arbitrary spatial support in the box, but no noncontractible loops, Pfaffian coefficients, or current propagators. Choosing \(k=1\) permits windows of length \(\lfloor N/9\rfloor\); choosing \(k=\lfloor N/36\rfloor\) gives widths of order \(N/12\) and a nonvanishing dimensionless clover overlap fraction in the large-period limit.

## Original long-clock sign

Each width-\(k\) clover pulse has full plateau and half-weight endpoints over \(k+1\) vertices. At lag \(t\pm1\), the only contributing pair is the pulse starting at 0 paired to the pulse starting at \(t\): other positive forward differences are at most \(t-d\) and \(d-1>k\), while wrapped differences are at least \(N-t\). Its sign is positive in A and negative in B. The neighboring clover autocorrelations agree with each other, \(X(t-1)=X(t+1)=X_1\), with
\[
|X_1|/B^2=
\begin{cases}
1/(4N),&k=1,\\
(k-1)/N,&k\ge2.
\end{cases}
\]
The central \(X_0=X(t)\) need not equal \(X_1\).

Use \(X_0\) in the two central \(c_i\) rows and \(X_1\) in the electric part of the centered slopes. Each centered propagator difference has the original coefficient \(\kappa=(a-a^{-1})/2\), \(a=1+m\), since the two neighboring autocorrelations agree. In the denominator the two terms proportional to \(X_0X_1\) cancel, and in the numerator the two \(X_1^2\) terms cancel. The resulting original square-vacuum-normalized numerator and denominator are respectively
\[
8\kappa^2 X_1 B^2(f^2-b^2),\qquad 8\kappa X_1 B^2(f^2-b^2),\qquad
 f=\frac{a^{t-1}}{1+a^N},\quad b=\frac{a^{N-t-1}}{1+a^N}.
\]
Thus both determinant signs reverse, while their quotient is the same \(\kappa\) on both orbits. Multiplication comes after each row is translated in its independent history.

These signs persist under the original conditional center average for each orbit. The probability of a bad face sign is at most \(66N^{-21}\) by the same \(15/16\) lower half-trace and six-face argument as the reference. The same \(1200 B^2 a^{t-1}\) per-row bound applies, since the unlifted electric angles here are no larger and each lift preserves neutral colour. At either mass the smaller determinant magnitude at the representative exceeds or equals \(B^4a^{2t-2}/(2N\,2592^3)\): use \(|X_1|/B^2\ge1/(4N)\), \(|\kappa|\ge1-a\ge1/2592\), and \((1-a^{2t})/(1+a^N)^2\ge(1-a)/4\). The reference determinant perturbation estimate divided by this lower bound gives relative error at most \(8\cdot1200^2\cdot66\cdot2\cdot2592^3 N^{-20}<10^{-11}\) for \(N\ge36\). This stability does not assert that the **center-averaged** local window laws agree, since conditioning center signs can involve distant data. The equal-window claim is for the representatives and their gauge/translation orbit averages.

Exact replay used 7,641 overlap and window checks for three widths over \(3\mid N,36\le N\le420\), and 4,536 integer checks of the determinant cancellation with unequal central and adjacent autocorrelations. The counting argument covers every admitted period and specified width. The equal local data and opposite long-clock signs rule out a deterministic pointwise sign implication based only on those averaged local gauges. Neither the unrestricted signed integral nor its score gate is resolved.
