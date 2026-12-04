# Integrate the dropped-action likelihood on the native proposal pair

Use the exact temporal-forest iid proposal of [the original confidence construction](WARD_NATIVE_ACCEPTED_PAIR_CONFIDENCE_ENVELOPE.md). Fix temporal forest gauge, keeping the true temporal seam holonomies and AP winding in the raw Pfaffian/cofactor. Write \(S=S_0+S_d\), where \(S_0\) retains precisely the nonwrap temporal plaquettes, and call \(\Pi\propto e^{-\beta S_0}dH\). For any original raw source vector \(F\), the normalized-by-positive-proposal integral is \(I=\mathbb E_\Pi[e^{-\beta S_d}F]\). No division by a per-field or conditional Pfaffian is required. A prescribed accepted-pair indicator measurable on that pair's exterior can be included identically; this does not remove any separate coverage error.

Keep pairs of spatial links at times \(3j,3j+1\) from [the AP-compatible packing](WARD_NATIVE_PACKED_PAIR_VARIANCE.md) and use only nonwrap pairs. For a prescribed pair \(i\), let its exterior be \(E_i\). Split \(S_d=S_{d,\mathrm{ext}}+D_i\) into dropped plaquettes not touching the pair and the remaining dropped deficits, each nonnegative. In the conditional Haar integral fix the exterior and define
\[
 Z_\ell(E_i)=\int \exp[-\beta(S_{0,i}+\ell D_i)]\,dH_i,\qquad
 M_\ell(G)=Z_\ell^{-1}\int e^{-\beta(S_{0,i}+\ell D_i)}G\,dH_i .
\]
Both denominator partitions are positive (also \(Z_2>0\)); \(\ell=1\) uses exactly the original conditional Wilson law. The \(\ell=0,1,2\) exponents have the **same** shared temporal chord because that plaquette is in \(S_0\). The external staples only change by linear combination. Thus all moments below are evaluated via [the physical paired disk contraction](WARD_NATIVE_PAIRED_DISK_GRAM.md), including the \(\ell=2\) same-field product of signed marked copies. The constant shifts from using plaquette deficits rather than characters must be retained in the partition ratios.

The exact proposal Rao–Blackwell estimator and its second moment on this pair are
\[
 Y_i=\mathbb E_\Pi[e^{-\beta S_d}F\mid E_i]
 = e^{-\beta S_{d,\mathrm{ext}}}\frac{Z_1}{Z_0}M_1(F),\quad
 \mathbb E_\Pi[e^{-2\beta S_d} FF^{\mathsf T}\mid E_i]
 =e^{-2\beta S_{d,\mathrm{ext}}}\frac{Z_2}{Z_0}M_2(FF^{\mathsf T}).
\]
The second matrix minus \(Y_iY_i^{\mathsf T}\) is the exact conditional covariance gain, so it gives a directional certificate for **the actual weighted canceled contrast**, rather than multiplying a bare conditional variance by a guessed sea scale. For accepted-pair selection apply the formula on the exterior event where that pair is selected. For deterministic packing, the conditional proposal law given the whole pack exterior is a product since no retained plaquette joins different pairs. The same hypergeometric ANOVA proof now applies to \(X=e^{-\beta S_d}F\) **under the iid proposal**, with projections \(X\mapsto Y_i\), so averaging \(q\) single-pair contractions removes at least \((2-1/q)/K\) of the packed conditional covariance, without rejection or genuine Wilson samples. There is no requirement that the Pfaffian factorize.

The earlier accepted-pair estimator instead draws the conditional proposal weight and multiplies it by the completed native pair mark \(M_1(F)\). That estimator is unbiased as well, but replacing the remaining weight by its exact conditional mean removes the following additional PSD noise **relative to that estimator**:
\[
 e^{-2\beta S_{d,\mathrm{ext}}}(Z_2/Z_0-(Z_1/Z_0)^2)\, M_1(F)M_1(F)^{\mathsf T}.
\]
This is separate from the gain relative to the wholly raw estimator; one should not add both gains. Off-diagonal Ward products still use independent proposal histories after exterior averaging. Original signed vacuum is another raw coordinate and is checked in the same units.

## Native N=36 flat exterior: nonzero variance loss with the actual oriented sea

On the stipulated \(36^3\times36\) [full heavy paired sea fixture](WARD_NATIVE_PAIRED_TWO_LINK_SEA.md), with the exterior all flat, the retained temporal chain has one external temporal staple per link and one shared plaquette. Four dropped spatial staples touch each link. Thus
\[
 S_{0,i}=3-u_0-v_0-u\cdot v,\quad
 D_i=8-4(u_0+v_0).
\]
At \(\beta=4\log36\), write \(\mathcal Z(A)=\int e^{A(u_0+v_0)+\beta u\cdot v}dH_i\); \(Z_\ell=e^{-(3+8\ell)\beta}\mathcal Z((1+4\ell)\beta)\).
After swapping to \(z=uv^{-1}\), integrate \(v\) by the exact quaternion exponential series and put \(y=(1+z_0)/2\). The pushforward of \(dH(z)\) is Beta \((3/2,3/2)\), so the following double series has all positive terms:
\[
 e^\beta \mathcal Z(A)=
 \sum_{n,k\ge0}
 \frac{A^{2n}(2\beta)^k}{n!(n+1)!k!}\,
 \frac{(3/2)_{n+k}}{(3)_{n+k}} .
\]
The checker uses the rational series at \(3^{-1},2^{-1}\) for \(\log2,\log3\), 70-digit directed arithmetic, \(n\le460,k\le180\), and tail bounds with successive-term ratio at most \(1/2\). Omitted terms use \(0\le \mathbb E[y^{n+k}]\le1\). It certifies
\[
 8.3359 < Z_0Z_2/Z_1^2 <8.3360,\qquad
 .02525 < Z_1/Z_0 < .02527.
\]
For the actual original raw vacuum mark \(F=p\), the full oriented native sea theorem gives \(M_1(p)/p_{\rm flat}>.13\); no absolute sea or spectator color substitution is used. At this exterior \(S_{d,\rm ext}=0\), so the conditional variance removed from the older estimator is \(>7.8\cdot10^{-5}p_{\rm flat}^2\), and the removed local noise divided by its squared conditional mean lies strictly between \(7.3359\) and \(7.3360\). This quantifies a real source of proposal noise on a native nonzero mark (the vacuum, not a propagated current). The exact conditional formulas apply also to actual propagated rows and arbitrarily small contrast scales, but their exterior-integrated means and uncertainty at those scales have not been evaluated. The frozen-flat fixture supplies no lower bound on the measure of relevant exterior configurations.

[Directed partition and variance replay](check_ward_native_proposal_pair_likelihood.mjs).
