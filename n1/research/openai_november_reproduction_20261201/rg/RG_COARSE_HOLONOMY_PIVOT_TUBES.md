# Coarse holonomy tube entropy with overlapping tree paths

Use the one-link density bound \(D_\beta=C(1+\beta)^{3/2}\) for the positive Wilson--Majorana law in the domain where its nonnegative fixed-degree sea polynomial gives that bound. This is a statement about the positive law, not the signed critical normalization.

Consider any finite embedded coarse graph whose coarse edges consist of mutually edge-disjoint fine paths. Choose a spanning tree and put one holonomy test on each of \(k\) selected fundamental cycles (one non-tree chord plus its tree path). Choose a fine pivot link on each selected chord. Tree portions may overlap arbitrarily: every test has exactly one pivot and contains none of the other pivots. Condition on all nonpivots. Along a pivot, conjugation, left/right multiplication, or inversion of the pivot brings the loop holonomy to its tested frame; all preserve Haar. Thus for test sets of Haar volume \(v_i\), the conditional one-link bound costs at most \(D_\beta v_i\). Integrating successively gives
\[
\mathbb P(\text{all tests}\mid\text{nonpivots})\le
\prod_i \min(1,D_\beta v_i).
\]
The same argument holds for ordered pivot elimination if the pivot of each current test is absent from all remaining tests. Test frames and sets must be fixed after conditioning on their nonpivot data and must not invalidate this elimination. The iteration uses conditional upper bounds with every other link fixed, not an independence assumption.

For a Haar ball about a specified group element of radius \(\delta\), \(v\lesssim\delta^3\); for a conjugacy-angle window around a noncentral value, \(v\lesssim\delta\). The bounds force entropy for windows narrower than \(O(\beta^{-1/2})\) and \(O(\beta^{-3/2})\), respectively, with sufficiently small prefactor. This controls a cycle-rank family of narrow coherent constraints, without assuming a micro-smooth configuration. It does not exclude broad coarse flux holonomies on a rough physical field or establish their prevalence.

## A long-path improvement in the positive-mass sea

At strictly positive sea mass \(d\), use \(\|D^{-1}\|\le d^{-1}\) by accretivity. For a simple oriented loop of \(\ell\) links, its prefix products \(P_j=U_1\cdots U_j\) are product-Haar coordinates. For a fixed unit generator \(H\), the circle action \(P_j\mapsto e^{ijtH}P_j\) gives
\(U_j(t)=P_{j-1}^{-1}e^{itH}P_j\) and rotates the full holonomy by \(e^{i\ell tH}\) on the left. The logarithm \(f(t)\) of the positive density along the orbit has
\[
f''(t)\ge -C\ell(\beta+d^{-2})\qquad(0<d\le1).
\]
The Wilson part has \(O(\ell)\) affected plaquettes, each a bounded trigonometric polynomial of degree at most four. For the sea part, the identity
\((\log \operatorname{Pf})''=\tfrac12\operatorname{Tr}[D^{-1}D''-D^{-1}D'D^{-1}D']\)
holds on the sign-fixed positive-mass branch (equivalently use \(\log|\operatorname{Pf}|\)). First and second variations have rank \(O(\ell)\) and bounded norms by the finite stencil. These facts prove the stated bound without an all-field inverse at negative mass.

Push forward \(t\mapsto\theta=\ell t\bmod 2\pi\). The folded density is proportional to \(F(\theta)=\sum_{k=0}^{\ell-1}\exp f((\theta+2\pi k)/\ell)\). The log-sum second derivative adds a nonnegative variance, so \((\log F)''\ge-C(\beta+d^{-2})/\ell\). Integrating the lower parabola around a maximum on the circle bounds the normalized folded density relative to uniform by \(M=C[1+\sqrt{(\beta+d^{-2})/\ell}]\). Averaging over the Haar-preserving orbit proves the same comparison inequality for every nonnegative holonomy test, with the comparison operator given by a uniform left multiplication in this one-parameter subgroup.

Average the comparison over uniform axes and iterate it four times on nonnegative holonomy functions. The increment law from a uniform unit axis and a uniform circle angle has Haar density proportional to \(\sin^{-2}\theta\) in SU(2), which lies in \(L^{4/3}\). Four-fold convolution has bounded Haar density by Young's inequality. Hence, conditioned on exterior links, the holonomy law has density bounded by \(C[1+\sqrt{(\beta+d^{-2})/\ell}]^4\). In particular the bound is \(O(1)\) for \(\ell\gtrsim\beta^2\) if \(d\asymp\beta^{-1}\). It gives no \(O(1)\) estimate at \(\ell\asymp\sqrt\beta\). Multiple tests can use the estimate in elimination order only when the varied links do not change remaining tests. The physical negative endpoint still lacks the requisite native inverse or a replacement for its log-Hessian bound.
