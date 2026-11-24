# Five one-link Fourier modes and the negative Wilson mass window

Human operator Li Botao. Original rank observation by OpenAI Codex; independent Wilson-route verification and interpolation estimate by OpenAI Codex. For the original adjoint Wilson–Majorana operator on periods at least three, every complementary source tensor, on any one-link quaternion geodesic \(U_*\exp(iu n\cdot\sigma)\), has Laurent powers only \(-2,-1,0,1,2\) in \(z=e^{2iu}\). This applies to the **unnormalized tensor**, including at singular fields; its norm is taken after interpolation. In particular the actual conditional orientation density bound \(D(\beta)\) in [the signed gap theorem](sign.md) can be replaced by
$$
 D_*(\beta)=450 e\,\frac{(1+\tan^2 d)^4}{\tan^2 d},
 \qquad d=\min\left(\tfrac12,\sqrt{2/(1+6\beta)}\right),
 \qquad \lim_{\beta\to\infty}\frac{D_*(\beta)}{1+6\beta}=225e.       \tag{1}
$$

**Rank of the source polynomial.** On the complexified adjoint fiber the axis rotation has three orthogonal rank-one spectral projections with eigenvalues \(1,z,z^{-1}\). Left multiplication by \(\operatorname{Ad}U_*\) preserves their ranks. The forward Wilson hop on the oriented bond has a spin projector of rank two tensored with this color matrix. Its charge-multiplied coefficient at either \(z\) or \(z^{-1}\) therefore has rank two. As a skew form on the two endpoint site spaces the reverse block is precisely minus the transpose of this same coefficient (the full skew identity holds for every \(u\)). Each corresponding full skew coefficient has rank four. The endpoint sites are distinct. In the exterior exponential write the two variable terms as \(zB_+\) and \(z^{-1}B_-\). Each two-form cubed is zero by its rank; the two even forms commute with one another and with the constant part. Their two truncated exponentials therefore have powers at most two in their own variables. Multiplying, applying any fixed fine source rows, or keeping the complete multilinear minor tensor preserves the five joint powers. Arbitrary gauge-dependent rows are restored only after taking the full comass bound. This proof concerns the original linear Wilson hops; a blocked gauge-dependent Schur complement need not have these Laurent powers.

**A tensor interpolation with its constants.** Write \(T(u)\) for that complementary tensor and \(F(u)\) for its norm. With \(x=\tan u\), the tensor \(Q(x)=(1+x^2)^2T(u)\) is a polynomial in \(x\) of degree at most four since \(z=(1+ix)/(1-ix)\). For \(0\le s\le1\), put
$$
 K(s)=450-4200s+12600s^2-15120s^3+6300s^4 .
$$
Direct integration gives \(\int_0^1 K(s)s^{j+1}\,ds=\mathbf 1_{j=0}\) for \(0\le j\le4\). Its degree-four Bernstein coefficients on the two half intervals, in increasing order, are \((450,-75,-75,-45/2,15/4)\) and \((15/4,30,30,-75,30)\), so \(|K(s)|\le450\). Taking the norm after the integral yields, with \(D=\tan d\),
$$
 F(0)\le450 D^{-2}\int_0^D\|Q(x)\|x\,dx
 \le\frac{225(1+D^2)^4}{D^2}\int_0^d F(u)\sin(2u)\,du .
$$
The last step uses \(\sin(2u)\,du=2x\,dx/(1+x^2)^2\). This avoids an interpolation bound exponential in 48.

For the adjoint image of a specified unit vector use the stabilizer-Haar disintegration and perpendicular circle of axes from [the actual one-leaf orientation calculation](../depth_two/three_leaf_review.md). At a given lift at least half the directions make the quaternion staple derivative nonnegative. Since its strength is at most \(6\beta\), the weight on \(0\le u\le d\) is at least its center value times \(\exp(-6\beta d^2/2)\ge e^{-1}\). Averaging the preceding tensor inequality over this favorable hemisphere of axes, extending its positive integral over the full circle and integrating the stabilizer gives (1). The radial quotient Haar density there is exactly \(\sin(2u)du\); no factor for three-dimensional link volume occurs. The argument is uniform in mass, source degree, exterior links, spin seams and external Wilson center twists.

**Physical mass range.** Keeping the tested box geometry and five independent private-edge cap estimates exactly as in the [physical sign proof](sign.md), replace its \(d_0\) by
$$
 d_*^{\rm base}=\min\left(2^{-22},
           \frac{(2^{-128}/6)^{1/5}}{2304D_*(\beta)}\right).
$$
For the improved even-side Neumann boxes in [the larger spin window](spin_seams_odd_window_review.md), use \(d_*=2^{25}d_*^{\rm base}\) at sufficiently large \(\beta\) and the same finite cube-to-cover factor \(D_N\) as there. Its private-star failure probability is still at most \(2^{-128}(d_*/d_*^{\rm base})^5=1/8\); this is the sole use of the density constant in that enlargement. The cube side diverges as a fixed multiple of \(\sqrt\beta\), and its relative finite-lattice correction tends to zero on \(\beta\) proportional to \(\log N\). Thus
$$
 \lim_{N\to\infty}\beta D_N
 =\frac{2^{25}(2^{-128}/6)^{1/5}}{2304\cdot1350e}
 =\frac{2^{-3/5}}{2304\cdot1350e\,6^{1/5}} .
$$
In particular every fixed \(b\) strictly below this number permits \(m=-b/\beta\) with a remaining accretive margin of order \(1/\beta\) in the enlarged box theorem. The signed-normalized minor bounds, parity and spin-seam estimates and the center-flux estimates using these twist-uniform inputs then apply on this interval. The previously published enlarged interval had the same leading expression with \(1350e\) replaced by \(6\cdot16\pi\cdot49(98\pi)^{48}e^{1/8}\). Their ratio exceeds \(10^{120}\). The new upper coefficient is between \(5.45\cdot10^{-8}\) and \(5.46\cdot10^{-8}\); its order in the running coupling has not changed. This bound on a positive-real-part region does not locate a nonperturbative critical mass.
