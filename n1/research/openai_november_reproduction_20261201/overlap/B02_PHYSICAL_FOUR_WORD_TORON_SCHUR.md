# B02 physical mass: actual Haar Schur bound on a four-word saturated toron dictionary

## Statement and precise scope

In the original adjoint overlap regulator at reviewed main a905311353a44b5a1f2ada90d032f6bf88018248, take two time slices and open no thermal seam. The original \(Z_m\), \(W_\beta\), AP temporal lift, full \(C D_m\), and \(\Theta\)-ordering are as in B04–B06 and B02_SATURATED_TORON_INTERACTING_OBSTRUCTION. Work in a \(2^4\) box, with the actual 1/120 fundamental plaquette cap provided by the declared smooth positive-type collar. For every \(0\le m\le1,\ \beta\ge0\), the exact reflected form on the four explicit gauge-invariant words described below is PSD. For \(m<1\) it is positive definite. This is a genuinely joint gauge–Majorana finite-cutoff test, not all B02 words or the physical running-limit theorem.

Let the real scalar probe \(B\ge0\) be a bounded continuous function of the fundamental trace of a plus-side oriented Polyakov loop in spatial direction 1 based at \(\mathbf x_0\), supported sufficiently near \(\sqrt2\) that its adjoint axial vector has length \(\ge99/100\), and strictly positive on a smaller interval about \(\sqrt2\). Define axial vector convention \(v(U)=[(\operatorname{Ad}U-\operatorname{Ad}U^T)/2]^\vee\). Its length is \(|\sin 2\vartheta|\) at trace \(2\cos\vartheta\). At each site of each slice take the same spatial loop and its unit axial vector \(u_t(\mathbf x)\). Outside the joint probe support use the bounded continuous extension \(v/\max(9/10,|v|)\). On the joint support the extension is the unit axis, as shown below.

Take two real orthonormal spin vectors \(\xi_1,\xi_2\) with \(\xi_1^T C\xi_2=0\), e.g. donor coordinate vectors 1 and 3, and the corresponding source vectors \(h_j(\mathbf x)=|\Lambda_{\rm sp}|^{-1/2}\xi_j\otimes u_1(\mathbf x)\). Let \(\Omega\) be the top plus-side Grassmann monomial. The four words are \(B\Omega,\ B\iota_{h_1}\Omega,\ B\iota_{h_2}\Omega,\ B\iota_{h_2}\iota_{h_1}\Omega\). Each contraction is gauge invariant because \(\Omega\) has determinant-one adjoint transformation and \(h_j\) is equivariant. All words are positive-time and bounded-coefficient; the large Grassmann degree is allowed in the all-finite-word interface.

## 1. Uniform small residual on every configuration in support

Transporting adjacent Polyakov loops along a transverse edge differs by a strip of two fundamental plaquettes. Norm telescoping of products of unitaries gives difference at most \(2/120=1/60\). The loop-direction conjugacy is exact on every configuration, no flatness assumption. Since the adjoint representation is 2-Lipschitz in operator norm and skew projection is contractive, the transported axial vectors differ by at most \(1/30\). From the basepoint, at most two transverse spatial steps suffice in a length-two torus (the loop direction preserves axial norm), so all axial lengths on both slices in the joint support are \(\ge99/100-2/30>9/10\). The bound
\[
\left|\frac v{|v|}-\frac w{|w|}\right|\le
   \frac{|v-w|}{\sqrt{|v||w|}}
\]
follows by expanding the square of \(|v-w|\). Thus along each of the three transverse directions, temporal included, the normalized mismatch is \(\le1/27\). The plus-to-minus and minus-to-plus temporal steps both obey this bound; the actual AP sign multiplies both sides of the comparison.

Let \(J\) embed the model two-time spin space into the full spin/color/site space using each \(u_t/\sqrt{|\Lambda_{\rm sp}|}\). It is isometric on the joint support and intertwines spin matrices. Write \(t_{1,2,3}=1\), \(t_4=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) for model shifts, and \(T_\mu\) for actual donor shifts. The pointwise transport bound gives \(\eta_\mu=\|T_\mu J-Jt_\mu\|\le1/27\) in the three transverse directions and \(\eta_1=0\). Since \(T_\mu,t_\mu\) are unitary, the corresponding adjoint-shift residual has exactly the same norm. Directional Wilson increments give
\[
H_0J-JH_{0,*}=
-\sum_\mu\big[P_\mu^-(T_\mu J-Jt_\mu)+
 P_\mu^+(T_\mu^*J-Jt_\mu^*)\big],\qquad P_\mu^\pm=(1\pm\gamma_\mu)/2 .
\]
The two terms for each direction act on orthogonal input and output spin channels, since \(T_\mu,J,t_\mu\) intertwine the spin projector. Thus the norm of that directional term is at most \(\eta_\mu\), not \(2\eta_\mu\). Multiplying by chirality preserves norm, so \(\rho=\|HJ-JH_*\|\le1/9\). Here \(H_{0,*}=\gamma_4t_4\) and \(H_*=\mathrm{chir}H_{0,*}\) satisfies \(H_*^2=1\).

The original collar gives \(H^2\ge g^2=1/2\). The difference of the sign resolvent representations is absolutely integrable:
\[
\operatorname{sign}(H)J-J\operatorname{sign}(H_*)
=-\frac1\pi\int_{\mathbb R}(H-is)^{-1}(HJ-JH_*)(H_*-is)^{-1}\,ds .
\]
This is the selfadjoint sign integral, with odd imaginary part and symmetric limits before taking the difference. Bounding the two resolvents by \((g^2+s^2)^{-1/2}\) and \((1+s^2)^{-1/2}\) gives a norm bound \(\rho/g\). It follows, in the literal half-normalization, that
\[
\|DJ-JD_*\|\le e:=\rho/(2g)\le1/(9\sqrt2)<1/12 .
\]
The comparator \(D_*=(1+\gamma_4t_4)/2\) is only an estimate on the actual embedded source rows. No field integration or measure is replaced.

## 2. Joint gauge integration and full 4 × 4 reflected block

Let the normalized conditional gauge probability be \(\mathbb P_{B,\beta}\propto B(U^\theta)B(U)\prod W_\beta\,dU\). The scale carrying the exact original normalization is
\[
p_{B,\beta,m}=\frac{\int B(U^\theta)B(U)\prod W_\beta\,dU}{Z_m}>0 .
\]
The numerator is strictly positive at every finite \(\beta\), since a neighborhood of a flat diagonal toron with chosen loop trace has positive base measure and collar. All original Berezin signs then follow from the saturation calculation in the previous note. More explicitly, put \(\epsilon=1-m\) and let \(K\) be the \(2\times2\) cross restriction of \(\gamma_4D_{0,1}\) to the two embedded spin rows. Its model value is \(1_2/2\), hence \(\|K-1_2/2\|\le e\). The two same-side restrictions \(b,b_-\) of \(CD\), with reverse minus ordering in \(b_-\), have model value zero because \(\xi_1^T C\xi_2=0\). Accordingly \(|b|,|b_-|\le e\), and the onsite identity part of \(D_m\) contributes zero *exactly* on these same-side rows. Full reflections relate \(\mathbb E b_-=\overline{\mathbb E b}\), and imply Hermiticity of the reflected Gram. Parity makes mixed even/odd entries vanish.

The normalized odd block is \(p_{B,\beta,m}\epsilon\,\mathbb E K\) and is bounded below by \(p_{B,\beta,m}\epsilon(1/2-e)1_2\succeq p_{B,\beta,m}\epsilon(5/12)1_2\) for \(\epsilon\ge0\). For the even block in order top, two hole, the top entry is \(p_{B,\beta,m}\), the off-diagonal is its multiple by \(\epsilon\mathbb E b\), and the two-hole diagonal is its multiple by \(\epsilon^2\mathbb E[\det K+b_-b]\). For an error matrix \(E=K-1_2/2\), \(\det K=1/4+\operatorname{tr}E/2+\det E\), so \(\operatorname{Re}\det K\ge1/4-e-e^2\). The complete conditional same-side covariance, not discarded, is bounded below by \(-2e^2\). The exact even Schur complement is thus at least
\[
p_{B,\beta,m}\epsilon^2(1/4-e-3e^2)
 \ \ge\ p_{B,\beta,m}(1-m)^2\,7/48.
\]
These claims hold without a large-\(\beta\) replacement, for all admissible configurations averaged with the original collar and both AP arcs. At \(m=1\) the holes are null; the top positive weight survives. At \(m>1\) the very same odd block is strictly negative, improving the prior toron obstruction on this specific \(2^4\) volume to every \(\beta\ge0\).

## 3. Scope of the algebra for larger cutoffs

With any two-slice box and the same neutral probe wherever its unit-axis chart exists, define link mismatch residual \(e(U)=\|HJ-JH_*\|/(2g)\) without using 2^4 uniform constants. The derivation gives the exact even Schur bound
\[
p_{B,\beta,m}(1-m)^2\left(1/4-\mathbb E e-3\,\mathbb E e^2\right)
\]
and odd bound \(p_{B,\beta,m}(1-m)(1/2-\mathbb E e)\). The elementary two-step uniform constants above do not transfer to long loop strips, growing time, a general source family, or the renormalized scale. Nor is the actual normalization factor \(p_{B,\beta,m}\) shown uniformly bounded below. B02 physical all-word positivity and the physical running normalized residual remain open. No score credit.

### Short-circle extension beyond the 2^4 box

For two temporal slices, any transverse spatial extents, and spatial loop length \(2\le L\le5\), take the plus-side scalar probe \(B\) to be the product over all plus spatial sites of a bounded trace function supported on \(|v|\ge99/100\), positive near trace \(\sqrt2\). This is still a finite bounded gauge-invariant word, and \(B^\theta B\) enforces the axial lower bound directly at every site. The flat diagonal toron ensures positive probe mass at any finite volume and \(\beta\). The transverse strip bound is now \(2L/120=L/60\) for the raw axial mismatch, hence \(\eta_\mu\le 5L/297\) each and \(\rho\le5L/99\). The sign-integral norm can be sharpened by Cauchy–Schwarz:
\[
\frac1\pi\int_{\mathbb R}\!\frac{ds}{\sqrt{(s^2+g^2)(s^2+1)}}\le g^{-1/2}=2^{1/4}<6/5.
\]
Thus \(e\le L/33\le5/33<1/6\). The odd lower bound has coefficient at least \(23/66\) in units \(p_{B,\beta,m}(1-m)\), and the even Schur coefficient at least \(43/1452\) in units \(p_{B,\beta,m}(1-m)^2\). This is uniform in the transverse dimensions before the unknown full normalization factor, while the probe is not a fixed local family as volume grows. It does not treat a growing shortest loop or physical thermal extent.

