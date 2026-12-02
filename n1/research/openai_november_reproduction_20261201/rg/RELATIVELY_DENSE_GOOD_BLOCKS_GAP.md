# A deterministic gap from relatively dense good macrocells

At any fixed depth, keep its actual composed covariance and the original Wilson operator. Let \(L=3^d\) be the terminal cell side. Suppose every bad terminal cell is within coarse graph distance \(R\) of a good cell. On each good cell suppose the actual site-supported average satisfies the local bound
\[
 \|\psi\|_{\rm good}^2\le a_L\,\mathcal E_{\rm good}(\psi)+b_L\|Q_{\rm good}\psi\|^2,
\]
with internal fine-link Wilson energy \(\mathcal E\); for depth two use the [actual matching estimate](ACTUAL_TWO_SHELL_RELATIVE_TRANSPORT_GAP.md). This is a condition on the realized histories, not an assertion that every depth already has these estimates. Assume the kernel lift contributes at least \(\gamma_d\|Q\psi\|^2\), supplied by the lower precision of its actual positive covariance.

For every bad cell select a nearest good cell and map each fine \(x\) in the bad cell to \(y(x)\) with the same relative fine coordinate in the chosen good cell. Join them by any chosen simple fine path of length at most \(\ell=RL\); the periodic seam acts by its original unitary. Telescoping the original covariant differences gives
\[
 \|\psi_x\|^2\le2\|\psi_{y(x)}\|^2
           +2\ell\sum_{e\in\mathrm{path}(x,y(x))}\|\nabla_U\psi_e\|^2 .
\]
A good site has at most \((2R+1)^4\) preimages. Each edge in these paths is reached from at most \((2\ell+3)^4\) possible starting sites (and appears at most once in their paths), so
\[
 \|\psi\|^2\le A_R\|\psi\|_{\rm good}^2+B_{R,L}\mathcal E(\psi),\quad
 A_R=1+2(2R+1)^4,\quad B_{R,L}=2\ell(2\ell+3)^4 .
\]
No comparison of gauge connections within the bad cells was needed. Combining the good estimate with the Wilson kinetic factor \(1/2\) gives the actual conditional lifted real gap at least
\[
 m+\min\left\{\frac{1}{2(A_Ra_L+B_{R,L})},
                \frac{\gamma_d}{A_R b_L}\right\}.
\]
This uses relative density, not uniform geometric alignment. The lower bound can deteriorate with \(R,d\), and a full bad-cell density or hole-radius estimate on the signed trajectory has not been proved. In sectors with large holes one can still retain their exact bad fields via [good compression](TWO_SHELL_GOOD_COMPRESSION_AND_BAD_SCHUR.md) at depth two rather than assert a uniform full-gap bound.

## Full bare cap on short temporal runs at depth two

On the stringent joint chart of the two-shell compression, the *massless* local good-cell lower bound exceeds \(g_0=0.0509\). At fixed transverse cell coordinates, suppose periodic temporal runs of bad cells have length at most eight, with at least one good cell in each column. Split runs between their neighboring good cells at the midpoint. Each segment has its one good nine-site interval and at most 36 bad fine sites on either side. Spend \(27/100\) of the original positive form on the local good estimates and keep the remaining temporal kinetic coefficient \(0.365\), dropping other nonnegative contributions. Along each fine time line, transport to a fixed anchor through its actual unitary links (including the AP sign) to compare to a scalar open Neumann interval. The comparison has constant potential \(0.013743\) on nine good sites.

For the largest 81-site interval, the scalar form exceeds \(0.000470\,I\). One exact check is the integer tridiagonal test after multiplying by \(10^6\) and subtracting 470: off-diagonal \(-365000\) and diagonal \(365000\deg(i)+13743\,1_{\{36\le i\le44\}}-470\), \(i=0,\ldots,80\). The successive leading minors from the tridiagonal recurrence are all positive (minimum floor of the consecutive pivot ratios is 316). On shorter segments, extend constantly at an endpoint to fill the absent bad wing; this costs no extra kinetic or potential energy and only increases the squared norm. Hence the actual **unmasked** fluctuation has gap at least \(0.000470-1/2592>8.4\,10^{-5}\) on the complete bare mass cap in these admitted histories. The finite-run condition with the specific cutoff eight is not implied by a general bounded-component result with an unspecified larger radius.
