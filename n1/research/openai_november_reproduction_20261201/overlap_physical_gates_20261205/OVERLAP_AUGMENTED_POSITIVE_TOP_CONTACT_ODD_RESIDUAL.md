# Original odd source: a positive augmented-top contact budget controls the missed-pole error

This replaces a pointwise full low-space ridge or full detector condition by a scalar positive first moment. No physical change to the original numerator, gauge law, mass, coupling, or contacts. The diagnostic enlargement is only a sufficient bound, not a different blocking result. Work within the actual admissible massless adjoint overlap sector, same \(\beta_N=4\log N\); use the previous compressed Kramers theorem.

## 1. Exact contact budget

On a given field put \(G=D^{-1}=I+iK_f\). Let \(P=Q_b^\ast Q_b\) be the genuine terminal projection, rank \(r\) fixed at physical resolution, and \(P^+\) its orthogonal enlargement by the literal fine odd row/column \(u,v\) and their orbits under chirality \(\Gamma\) and Majorana antiunitary \(J=C_f^{-1}\mathcal K\). It suffices to add \(u,v,\Gamma u,\Gamma v,Ju,Jv,\Gamma Ju,\Gamma Jv\), so rank growth is at most eight. Charge and chirality close this span, since \(\Gamma^2=1,J^2=-1\), and they commute in the usual Euclidean charge convention (an anticommuting phase convention also gives the same orbit closure). The choice is a Borel projection, covariant if the original source is transformed along with the gauge configuration. Write \(\tau=(bc_b)^{-1}\), and define the stripped positive contact densities
\[
 S_P=\frac{|\mathrm{Pf}(C_f(D+\tau P))|}{(1+\tau)^{r/2}},\qquad
 S_{P^+}=\frac{|\mathrm{Pf}(C_f(D+\tau P^+))|}{(1+\tau)^{\mathrm{rank}(P^+)/2}} .
\]
The first differs from the original top density by only a deterministic positive normalization. The second is separately defined on the very same field, with standard quadratic Gaussian type contact and no changed physical law in the conclusion. For nonsingular \(D\) put \(p=|\mathrm{Pf}(C_fD)|\), \(f=S_P/p\), \(f^+=S_{P^+}/p\). With \(s=\tau/(1+\tau)\) and the off-diagonal chiral block \(L\) of \(PK_fP\), the exact determinant lemma and Kramers doubling give
\[
 f=\prod_\ell(1+s^2 t_\ell^2),
\]
where \(t_\ell\) retains one singular from each doubled pair of \(L\), padding zeros if chiral dimensions are unequal. The analogous formula holds for \(f^+\) and \(L^+\). Compressing independently on the two chiral sides gives \(t_\ell^+\ge t_\ell\) termwise (min-max of approximation numbers and doubling). Expand both products into nonnegative elementary monomials, padding with unit factors. All differences are nonnegative, and retaining only degree one gives
\[
 f^+-f\ \ge\ \frac{s^2}{2}(\|L^+\|_{\mathrm{HS}}^2-\|L\|_{\mathrm{HS}}^2).
\]
The parenthesis is exactly the square sum of matrix blocks with at least one direction outside original \(P\), not a hypothesis on eigenvectors, winding, or occupancy. Consequently \(S_{P^+}\ge S_P\). No determinant expansion of the physical denominator is discarded.

## 2. Original numerator and conditional probability

Use physical \(n=\mathrm{Pf}(C_fD)\,u^\ast Gv\) without projecting or changing \(u,v\). The identity
\[
 u^\ast Gv = (Pu)^\ast G(Pv) + u^\ast(I-P)v
           + i\,u^\ast (P^+ K_f P^+-P K_f P)v
\]
holds exactly. The first term is the represented detector term, the other two constitute missed-row error \(n_{\rm miss}\) after multiplication by the original Pfaffian. Let \(q=\|u\|\|v\|\) and \(k=\|L\|\). The actual represented term has \(|(Pu)^\ast G(Pv)|\le q\sqrt{1+k^2}\), and \(f\ge1+s^2k^2\). The omitted Hermitian chiral matrix has operator norm at most \(\|L^+-L\|_{\mathrm{HS}}\) (pad \(L\) with zeros). Hence
\[
 \frac{|n_{\rm miss}|}{S_P}\le
 \frac q f+\frac{\sqrt2\,q}{s\sqrt f}\sqrt{\frac{S_{P^+}}{S_P}-1}.
\]
On the actual detector event \(k\ge1/(a\varepsilon)\), with \(\tau\asymp a\), \(\varepsilon\le1\) and the physical row scale \(q\le C a\), this is bounded by
\[
 C a\varepsilon^2 + C\varepsilon \sqrt{S_{P^+}/S_P-1},
\]
and the represented term is bounded by \(C\varepsilon\). Thus the source mismatch needs only *one* positive first moment, not a square root of a second moment and not unsigned \(|D|^{-1}\) control on all modes.

For any true conditional family \(\mathcal F\), let \(\nu_P\) have density proportional to \(W S_P\) on \(\mathcal F\), with the same genuine Wilson/collar law \(W\); let \(B_{\mathcal F}=(\int_\mathcal F W S_{P^+})/(\int_\mathcal F W S_P)-1\). Then on the detector event the expected absolute missed/raw ratios obey the corresponding bound \(C\varepsilon(1+\sqrt{B_{\mathcal F}})\) (Cauchy–Schwarz), with the trivial deterministic adjustment in the displayed estimate. Moreover
\[
 \nu_P(k\ge(a\varepsilon)^{-1},\, |n_{\rm miss}|/S_P>
 C a\varepsilon^2 + h)
 \le C\,\varepsilon^2 B_{\mathcal F}/h^2 .
\]
No probabilities of detector event itself or complement asserted. A contact budget as large as \(o(\varepsilon^{-2})\) still yields vanishing raw weight on the resonant event if actual top mass is bounded in the original normalization. For a finite or infinite source sum use its literal contracted row decomposition. Apply termwise after stripping each corresponding contact; if total \(\sum q_i=O(a)\) and the \(q_i/a\)-weighted budget remains bounded, the same conclusion follows by weighted Cauchy–Schwarz. Do not assume this norm scaling for a new decomposition.

## 3. Same-history annealed derivative version

Instead of comparing endpoint actions, put \(R=P^+-P\), \(V_t=\tau P+tR,\ 0\le t\le\tau\). Divide the interpolated Pfaffian magnitude by \((1+\tau)^{r/2}(1+t)^{\mathrm{rank}(R)/2}\). The determinant lemma with \(G=I+iK_f\) gives the same chiral product using \(W_t^{1/2}K_f W_t^{1/2}\), where \(W_t=V_t(1+V_t)^{-1}\), and no additional scalar factors. Increasing \(t\) grows all its singular values by contraction comparison: \(W_{t_1}^{1/2}\) is \(W_{t_2}^{1/2}\) multiplied by a commuting contraction for \(t_1\le t_2\), on both chiral sides. Therefore the stripped contact density is monotone pointwise at the actual same history. On its nonsingular set its logarithmic derivative is
\[
 \frac12\Re\operatorname{Tr}\bigl[(D+V_t)^{-1}R\bigr]
 -\frac{\mathrm{rank}(R)}{2(1+t)}\ge0 .
\]
Integrating this derivative against the true interpolated contact density and \(W\), rather than differentiating a gauge-normalized signed amplitude, gives exactly the endpoint contact budget. All fixed roots and orientations stay in the source defining \(R\); no independent law for the two shapes was introduced.

## 4. Actual controlled families, and limitation

A sufficient conditional family consists of original admissible fields in which the true overlap has a fixed-dimensional low cluster (\(\dim\Pi\le d_0\)), \(|D_\ell|\le C a\), high gap \(|D_h|\ge c a\), and \(\|Q_bx\|\ge c_0\|x\|\) on \(\Pi\). These conditions are uniform across the family; no toron angles needed. Then both top low Schurs have all singular values comparable to \(a\), uniformly through true zeros: the exact high-contact compression \(I+\tau Q_hD_h^{-1}Q_h^\ast\) has real part at least identity and bounded norm, so its inverse has real part at least a fixed constant. The low Schur real part gains \(c\tau Q_\ell^\ast Q_\ell\); the original gap and detector give the lower bound, and the exact formula gives the upper bound. Enlarged \(Q^+\) inherits detector lower and rank ≤r+8; each high Pfaffian determinant update lies between one and a fixed constant. Hence \(S_{P^+}/S_P\le C\) pointwise: an actual conditional probability bound, for the entire true family, with either arbitrary correlated site-dependent shape fluctuations or any other law supported there. It is not an assertion that such a family is ambient-typical. One way to guarantee family conditions is an open original-field background neighborhood: if the reference low cluster is separated by a gap \(c a\), then \(\|\gamma_5(D-D_0)\|\le c' a\) preserves its dimension, compressed detector margin, and high gap by spectral projection perturbation; a fixed common Wilson kernel gap translates sufficiently small gauge-aligned sup-link changes \(O(a)\) into this norm bound. Shape fluctuation scale is only a sufficient controlled choice. The useful novelty of Sections 1–3 is that none of these low-rank or full-detection conditions are required if the scalar augmented mass budget can instead be shown by an actual ambient argument.

On fields with zero Pfaffian use continuity of polynomial raw/top ratios where the projections are continuous and positive top variance persists; alternatively restrict to nonsingular fields and treat the singular set separately. No global negligible-zero assumption in an unclassified admissible component. Even without positive top at the endpoint, the monotone density and budget identities extend by continuity whenever fixed-rank contacts extend along a nonsingular path. Open target: bound the actual enlarged-contact budget for rough physical fields, or use it to isolate their weighted complement. No score claim.

### Independent domain check
The determinant/interlacing and missed-row inequalities written with \(D^{-1}\) use nonzero vacuum or controlled continuation on fixed-rank augmentation strata. The separate accretive high/low same-field contact comparison is valid through exact zeros under its fixed-rank low window and terminal injection, even if the singular fine-field component is not approximated by nonsingular fields on that component. It does not by itself supply the full original \(T_b/Z_0\) bound, detector-event coverage, or identification of a local Wilsonian mass.
