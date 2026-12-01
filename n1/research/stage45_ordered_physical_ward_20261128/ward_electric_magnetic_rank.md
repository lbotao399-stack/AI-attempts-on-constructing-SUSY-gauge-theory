# Electric and magnetic mass projections are identifiable in the ordered Ward reference

Use the two spin traces of the original Wilson Ward construction, but for this diagnostic keep \(\chi^E(0)\) and \(\chi^B(0)\) as separately labelled probes. The physical mass prescription still uses their sum. The four-row design with columns \(\tau,c_E,c_B\) from [the E07 inventory][e07] has rank three in the ordered continuum at every real scaled mass \(z=Nm\). Its least singular value in canonical units has a positive minimum on each compact interval. The diagram estimate in [the formal one-loop projection][source] then gives the common leading coefficient \(\alpha_*\) in both mass columns, with error \(O_M(N^{-1}(1+\log N)^2)\) in that formal expansion. This is a source identifiability and perturbative statement. It does not establish the electric and magnetic coefficients of the simultaneous compact regulator.

## Complete two-probe continuum design

Use the thermal kernels of the [ordered physical mass window][window] at \(s=t/N\in(0,1/2)\). For lattice spatial continuum momentum \(x\ne0\), put \(q=|x|\), \(\varepsilon=\sqrt{q^2+z^2}\), and set
\[
 A=24\sum q^2G_q V_\varepsilon,\qquad
 B=-24\sum q^2G_q' F_\varepsilon,\qquad
 U=24\sum q^2G_q F_\varepsilon,\qquad
 a=36F_{|z|},\quad b=36V_{|z|}.
\]
All sums are over \(x\in2\pi\mathbb Z^3\setminus\{0\}\). Here \(A,B,U,a,b>0\). Let \(p\in(1/2,1]\) be the fraction of the full zero-spatial-momentum vector channel in the electric channel. The actual compact ordered harmonic coefficient gives \(p=2/3\), and the strictly nonzero-mode central Gaussian gives \(p=1\). Set
\[
 D_E=A+p b,\quad D_B=A+(1-p)b,\qquad
 L_E=U+p a,\quad L_B=U+(1-p)a .
\]
The complete vector traces of the two clover sources are \(D_E,D_B\) on the diagonal and \(B\) in both cross positions. The scalar traces are \(-zL_E,+zL_B\) on the diagonal and zero off the diagonal. Indeed the scalar spin trace requires identical planes. The vector mixed trace is the same in both plane orders, and yields the \(-G_q' F_\varepsilon\) term with its original sign. The zero-spatial-momentum weights in the compact case come from the electric \(-2/N\) and magnetic \(+1/N\) color-summed covariances in PR 81. The strict central Gaussian uses \(-3/N,0\), respectively.

Let \(\rho=-B'>0\). Using \(G_q''=q^2G_q\), \(F_\varepsilon'=-V_\varepsilon\), and \(V_\varepsilon'=-\varepsilon^2F_\varepsilon\) gives
\[
 U'=-(A+B),\qquad A'-B'=-z^2 U,\qquad a'=-b,\quad b'=-z^2a .
\]
Hence, with rows \((E,1),(E,2),(B,1),(B,2)\) indexed by the probe and spin trace, the three columns are
\[
 \begin{pmatrix}
 -\rho-z^2L_E & -zL_E & 0\\
 z(D_E+B) & D_E & B\\
 -\rho & 0 & zL_B\\
 0 & B & D_B
 \end{pmatrix}.
 \tag{1}
\]
The first column uses \(T_0=\gamma_0\chi^E\) and the original central derivative in the continuum scaling. In particular both mixed electric–magnetic vector channels are present.

At each nonzero \(q\),
\[
 \frac{-G_q'F_\varepsilon}{G_q V_\varepsilon}
 =\frac q\varepsilon\tanh(q(1/2-s))\tanh(\varepsilon(1/2-s))<1 .
\]
Thus \(0<B<A\) and \(K=D_E D_B-B^2>0\); the last two design columns are independent. At \(z=0\) the first and third rows immediately exclude their span for the first column since \(\rho>0\). At \(z\ne0\), if the first column were \(x\) times the second plus \(y\) times the third, its two vector rows would force
\[
 x=\frac{z(D_E+B)D_B}{K},\qquad
 y=-\frac{zB(D_E+B)}K .
\]
Its two scalar rows would then force
\[
 \rho=\frac{z^2B}{K} L_E(D_B+B)
      =\frac{z^2B}{K} L_B(D_E+B) .
\]
But their difference before the common factor is
\[
 L_E(D_B+B)-L_B(D_E+B)=(2p-1)[a(A+B)-bU]>0 .
\]
For the strict inequality, \(U/A\) is the positive weighted average of \(F_\varepsilon/V_\varepsilon\), and this ratio is strictly decreasing in \(\varepsilon\ge0\). The larger ratio at \(|z|\) is \(a/b\). This proves rank three at each \(z\). The sums and derivatives are continuous uniformly on compact intervals by their exponential tails. At the pinned time \(s=1/3\), continuity and compactness give the asserted positive singular-value minimum.

The exact finite-lattice ordered gauge and fermion modes have the same pole comparison as in the [physical mass window][window], with the same separated contact supports and canonical powers. Applying it separately to these four source projections gives convergence to (1) uniformly on compact \(z\), also after one mass-window derivative. Thus the design has the finite-lattice rank margin for all sufficiently large \(N\). One may choose three independent rows locally or use a single full four-row least-squares projection to avoid changes of minor.

## The two formal mass columns

Use canonical units \(C_E=N^4c_E^{(0)}, C_B=N^4c_B^{(0)}\), \(S=N^5s^{(0)}, T=N^5\tau^{(0)}\); the superscript denotes the leading channel after division by \(g^2\). The separated Ward defect defined by the current equation has canonical vector \(-S-z(C_E+C_B)\). The continuum separated free equation is \(\partial_s S_0=-z\chi\) for each probe. The finite-spacing pole comparison gives this vector \(O_M(N^{-1})\) at the ordered reference and the same bound after one \(z\) derivative. These estimates apply also to the strictly central Gaussian case with \(p=1\).

The [complete formal source-diagram estimates][source] apply to each separate electric or magnetic probe, since their vertex and gauge-invariance identities apply to each clover spinor and their contractions are the same tensor restrictions. The constant gluino self-energy contributes \(\alpha_*\partial_m\) on each full channel, and all remaining canonical channel changes have order \(O_M((1+\log N)^2)\). Consequently the relative order-\(g^2\) defect vector is
\[
 N\alpha_*(C_E+C_B)+O_M((1+\log N)^2).
 \tag{2}
\]
In this differentiation the physical bare mass multiplying the channel is held fixed as the covariance receives its self-energy insertion. The identity
\(-(\partial_m S+z\partial_m(C_E+C_B))
 =N(C_E+C_B)-\partial_m[S+z(C_E+C_B)]\)
gives (2) with the correct sign and scale.

Project (2) on the three-column tree design, in variables \(A_{\rm mix},N\mu_E,N\mu_B\). The uniform rank bound gives \(\mu_E=\alpha_*+O_M((1+\log N)^2/N)\) and the same for \(\mu_B\). This is unchanged if the coefficients are defined by differentiating the full formal least-squares fit. Its zeroth-order solution and residual are \(O_M(N^{-1})\), while the design derivative is \(O_M(N+(1+\log N)^2)\). The associated derivative terms therefore remain \(O_M(1)\) in the canonical right-hand side. The finite-lattice full column normalization is essential to this argument, because a separate one-probe quotient cannot by itself identify both entries.

[e07]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/team_20261124/e07/README.md
[window]: ordered_ward_physical_window.md
[source]: ward_source_connection_diagrams.md
