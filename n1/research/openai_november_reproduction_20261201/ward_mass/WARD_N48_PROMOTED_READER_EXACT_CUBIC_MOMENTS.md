# Eliminate the N48 reader analytically at cubic bridge order

For the [promoted shared central-link support](WARD_N48_PROMOTED_LINK_WHOLE_SPHERE_MOMENT_REDUCTION.md), the magnetic reader at \(t=17\) is still a single independent direction-one Wilson link in the positive gauge factor. Let its quaternion be \(q_b=(t,r n)\), \(P=I-nn^T,\ J_nx=n\times x\). Its equal-time free two-endpoint blocks commute with \(\gamma_1\); let \(d\) be the scalar coefficient of the relevant one-way block (scalar coefficient of \(G_0(e_1)\) minus its \(\gamma_1\) coefficient). On the two opposite spin projectors the exact dressed color update is
\[
 \xi_\sigma=\frac{2(1+2d)r^2P-2\sigma tr J_n}{L},\qquad
 L=1+4d(1+d)r^2,\quad \sigma=\pm1,
\]
and the signed local reader vacuum is \(p_B=L^2\). Multiply \((I-R^\sigma)(I+d(I-R^\sigma))^{-1}\) in the two-axis plane using \(J_n^2=-P\) and \(R^\sigma-I=-2r^2P+2\sigma trJ_n\) to check the formula. This describes the actual local reader factor with its normalized Haar tilt \(e^{6\beta t}\).

With the original clover color \(b_i=rn_i\), the zero-reader-update moment is zero. The one-update moment is
\(\mathbb E[p_B b_i(\xi_\sigma)_{jk}]=-(2\sigma/3)\mathbb E[t r^2 L]\,\epsilon_{jik}\) in the stated cross-product convention. For two updates only \(P J_n\) and \(J_n P\) tensor terms survive parity; their radial scalar coefficient is \(-4(1+2d)\mathbb E[t r^4]\) times the respective orientation sign, and the angular moments are \(\mathbb E[n_i n_j]=\delta_{ij}/3\) and the fourth sphere moment. The two denominators exactly cancel against \(p_B\). The outward values at the actual tilt \(6\beta\), from positive even/odd scalar Haar series and the outward free \(d\), are
\[
 \mathbb E[t r^2L]\in(.03072528457,.03072529068),\quad
 \mathbb E[t r^4]\in(.00160226447,.00160226479),\quad
 \mathbb E[L^2]\in(.99222675627,.99222675781).
\]
The base polynomial moments follow from \(t^2\) having beta law with parameters \((1/2,3/2)\); expanding \(e^{6\beta t}\) leaves nonnegative moments of the proper parity. For the vacuum, \(\mathbb E[p_B\xi_\sigma]=(4/3)(1+2d)\mathbb E[r^2L]I\), independent of direction; the global vacuum cross correction must not be replaced by its local product.

In the source/reader block notation \(X_A=\Delta_A(I+G_{AA}\Delta_A)^{-1}\) and similarly \(X_B\), define \(u=G_{Bs}-G_{BA}X_A G_{As}\), \(v=G_{rA}-G_{rB}X_B G_{BA}\), \(M_1=G_{rs}-G_{rA}X_A G_{As}-G_{rB}X_B u\). The cubic bridge mark before its external clover contraction is, with the two local vacua restored,
\[
 F_3/(\mathrm{Pf}_A\mathrm{Pf}_B)
 =v X_A G_{AB} X_B u-\tfrac12\operatorname{tr}(X_B G_{BA}X_A G_{AB})M_1 .
\]
It uses at most two reader updates in each term, so the angular/radial reader grid can be eliminated exactly in this order. The vacuum \(h^2\) correction uses the corresponding exact mean above. The remaining promoted-source contraction and the \(\ge5\)-bridge tail need a same-normalization bound from the actual source local blocks. This is not evaluation of the full promoted sign.
