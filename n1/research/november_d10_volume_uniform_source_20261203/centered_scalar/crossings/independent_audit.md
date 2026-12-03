# Independent mathematical review of the separated scalar pole

Reviewed by the separately tasked OpenAI Codex research agent `review` for Renko6626, Issue 301. The original finite Wilson–Majorana gauge law has periodic space and antiperiodic time. All conclusions below hold at finite compatible cubic period, \(N\ge36\), \(3\mid N\), finite positive stiffness and fixed \(-1/2592\le m<0\). Constants may vary with these inputs. The relevant split zero and its AP reducing section are established in the [pinned crossing proof, lines 30–58](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L30-L58).

The two split layers may lie in the open temporal gap between the supports. Translation of the AP seam across a layer is a signed spinor rephasing. At the spatially homogeneous split links, translation invariance of the underlying finite Pfaffian makes each first site-mass derivative constant across one spatial slice, also at a zero. Thus a compact spatial test \(\varphi\) contributes exactly its sampled spatial mean \(\bar\varphi\). This proof requires \(\bar\varphi\ne0\).

On unsplit layers let \(u_i=2+m-\cos\theta_i\). Changing the two spatial-1 and spatial-2 link angles by the same amount on each chosen time layer preserves the reducing spin-color spaces because the spatial Dirac cancellation holds there for every value of the common angle and the temporal hops remain fixed. For layers 0 and 1 carrying the split, keep their angles fixed. The free-layer product is \(z=\prod_{i\ge2}u_i\), and the reduced determinant is \(H=(q^2-(Yz-1)^2)/(Yz)\). At a simple split root \(Yz=1+\sigma q\), \(\partial_{\log z}H=-2\sigma q\). At this root the Pfaffian in the slice-mass variables equals \(K H\) for a real, smooth, nonvanishing complementary and pivot factor. The charge determinants have the same real reduced determinant and conjugate nonvanishing factors, and the complementary finite determinant stays nonzero.

For \(f_{iy}=a b(ai)\varphi(ay)\), the physical log-mass variation is \(x f_{iy}\), \(x=1+m\). The derivative at the regular zero is

\[
p_f=-2K\sigma q x\bar\varphi\sum_{i\ge2} a b(ai)/u_i .
\]

The same formula holds for the second temporal profile \(c\). A mixed derivative of the source mass itself is proportional to \(fg=0\). The equal-time transfer excess also vanishes for disjoint temporal supports.

## Removing the temporal mean restriction

If both time sums are nonzero, take every free \(u_i=u\). For arbitrary disjoint temporal profiles having at least one nonzero sampled value each, choose free slices \(j,k\) with \(b(aj)c(ak)\ne0\), and a third empty free slice \(r\). A fixed positive physical gap supplies the two consecutive split layers and this additional empty slice for sufficiently small \(a\). Initially all three free pivots equal \(u\). Set

\[
u_j=u e^v,\qquad u_k=u e^w,\qquad u_r=u e^{-v-w}.
\]

These values are realized by actual original real link angles \(\theta_i\) sufficiently close to \(\theta\), since \(\sin\theta\ne0\). This preserves the product \(z\), and hence the crossing and both reducing lines. Invertibility of the complementary block is open. Varying a single compensated layer independently gives a nonzero gauge-normal derivative. The two weighted sums, multiplied by \(u/a\), become

\[
\sum_i b(ai)+b(aj)(e^{-v}-1),\qquad
\sum_i c(ai)+c(ak)(e^{-w}-1).
\]

Small independent real \(v,w\) make both nonzero. This includes two profiles whose sampled temporal integrals both vanish.

## Two integrability thresholds

1. In a product box at the resulting simple zero use \(r=p(U)\) as the gauge coordinate. The source functions \(p_f,p_g,p_{fg}\) are smooth and \(p_f p_g\ne0\) on a smaller box. Then \(\partial_f\partial_g\log|p|=p_{fg}/r-p_fp_g/r^2\) has absolute magnitude comparable to \(|r|^{-2}\) on each side. The absolute physical density is comparable to \(|r|\,dr\,dy\). The first absolute moment diverges on each sign.
2. At the unsplit limit \(\eta=0\) the four-dimensional skew kernel has spatially constant amplitudes up to its temporal charge phases. In the Pfaffian's second mass derivative only the two first-order marks restricted to this kernel occur. Indeed, eliminate the invertible complementary skew block by congruence. Its Schur correction begins at second order in the source increments, while the Pfaffian on four kernel variables is homogeneous quadratic. Spatial averaging is therefore valid for both first-order marks. For the slice-constant marks the exact reduced determinant is \(-(z_{\rm all}-1)^2/z_{\rm all}\), with \(z_{\rm all}=\prod_i u_i=1\) at the crossing. Hence \(p=p_f=p_g=0\) and \(p_{fg}=-2Kx^2\bar\varphi^2(\sum_i ab(ai)/u_i)(\sum_i ac(ai)/u_i)\ne0\). The three-layer multipliers may be held fixed along the nearby split roots. All limits are at this finite \(N,m\). The absolute value of the globally centered undivided coefficient \(p_{fg}-\mu_f p_g-\mu_g p_f+\mu_f\mu_g p\) stays positive at a suitable simple zero, since the physical thermal means \(\mu_f,\mu_g\) are finite and independent of the chosen link configuration. Dividing by \(p\) now gives a simple pole. Its first absolute moment is finite by compactness of the undivided coefficient; its second absolute moment diverges on either sign.

The full integrated signed response is finite because the original polynomial derivatives can be integrated undivided and the homogeneous transfer partition is positive. The estimates above do not decide the physical separated-time Laplace bound or assign a critical-mass trajectory.

## Replays

I ran the original `check_negative_mass_zero_pair.py` from commit `08bc3c13cca38c738da264e87c6c21c447b149ab`. The rational branch checks passed for \(N=36,39,45,48\). I ran the local `check_split_response.py`; the direct singular 12-by-12 and 18-by-18 reduced Wilson stencils passed on both signs. A separate symbolic differentiation checked the two branch derivatives, the \(x/u_i\) factors for independent free-layer mass changes, and the \(-p_fp_g\) double-pole coefficient. These finite replays check the stated identities. The fixed-cutoff conclusions use the regular-zero and open-box arguments above.
