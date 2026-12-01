# Independent review of the fixed-time chiral estimate

Issue 149, Wilson–Majorana B08. Human operator Li Botao. Independent AI calculation by OpenAI Codex on `a25103142b8b155ab37de405e5b536943a942658`. Fix $m=1/2592$. Use the [original chiral decomposition](chiral_numerator_slice.md) $S=D_m^{-1}=E+O$, with even and odd parts under conjugation by $\gamma_5$.

**Orientation and the two free matrix elements.** For a positive spatial fine bond $x\to y=x+e_i$ the ordered Wilson hopping blocks are $-P_-R$ and $-P_+R^T$, where $P_\pm=(1\pm\gamma_i)/2$ and $R$ is its adjoint rotation. Under $R\mapsto e^{sJ}R$ with a real antisymmetric color generator $J$, the reverse rotation has derivative $-R^TJ$. At $R=I$, therefore,
$$
 \partial S_{zs}=S_{zx}P_-J S_{ys}-S_{zy}P_+J S_{xs},\qquad s=x,y.
$$
In the free infinite lattice $S_{xx}=S_{yy}=aI$, $S_{yx}=bI+c\gamma_i$ and $S_{xy}=bI-c\gamma_i$. Write $B=m+\sum_{\mu\;\mathrm{directions}}(1-\cos p_\mu)$ and $H=B^2+\sum_{\mu\;\mathrm{directions}}\sin^2p_\mu$ for the scalar numerator and denominator of the Fourier inverse. With normalized integration over the four-dimensional momentum torus,
$$
 a=\int B/H,\qquad b=\int B\cos p_i/H,\qquad c=\int \sin^2 p_i/H.
$$
The positive sign of $c$ comes from $e^{ip_i}(-i\sin p_i)$. Write $d=b-c$. Then
$$
 a-d=\int\frac{B(1-\cos p_i)+\sin^2p_i}{H},\qquad
 a+d=\int\frac{(1+\cos p_i)\left[m+\sum_{\mu\ne i\;\mathrm{directions}}(1-\cos p_\mu)\right]}{H}.
$$
As a polynomial of the four coordinates $u_\mu=1-\cos p_\mu$, $H$ has derivative $2(m+1+\sum_{\nu\ne\mu\;\mathrm{directions}}u_\nu)>0$ in each coordinate, so $H\le(m+8)^2$. The two numerator integrals are $m+5$ and $m+3$. In particular $a-|d|\ge(m+3)/(m+8)^2>0$.

For either source let $E_x,O_x,E_y,O_y$ denote the parity parts of the two columns into the same destination block. The following are identities for the derivative evaluated with the four free local matrix elements, for arbitrary incoming columns:
$$
 2\begin{pmatrix}\partial E_x\\\partial E_y\end{pmatrix}
 -\begin{pmatrix}dE_x-aE_y\\aE_x-dE_y\end{pmatrix}J
 =-\begin{pmatrix}d&a\\a&d\end{pmatrix}
    \begin{pmatrix} O_x\gamma_iJ\\O_y\gamma_iJ\end{pmatrix}.
$$
The least singular value of the scalar matrix is $a-|d|$. For the unit oriented rotation generators in the three orthogonal color planes, $\sum_{J\;\mathrm{three\ generators}}JJ^T=2I$. The same identity and error bound apply to a whole destination slice by stacking its rows. I checked the two product orders, both derivative signs and the color identity with 108 exact integer matrix comparisons on noncommuting source columns.

**Massive locality and the original weighted derivative.** The Wilson hopping can be written as a sum of four unitary direction operators, each a direct sum on complementary spin projectors. For the Neumann series in that hopping divided by $4+m$, the operator-norm tail from degree $R$ onwards is at most $m^{-1}(4/(4+m))^R$. Move the antiperiodic seam away from the two source sites; its common site sign there cancels from the four local blocks. The Taylor terms of degree less than $R$ in a flat ball containing the $R$-neighborhood of both sites coincide with the infinite free ones on sufficiently large periods. Replacing internal rotations within $\epsilon$ of identity by identity costs at most $4\epsilon/m^2$ in inverse norm by the resolvent identity. Hence the derivative error from the free local matrices and the bond rotation itself is bounded by an arbitrarily small fixed multiple of $\|S_{zx}\|+\|S_{zy}\|$. First choose $R$, then $\epsilon$, depending only on $m$. After summing generators the odd part of the error is absorbed by the strict singular-value bound above.

Let $P$ denote the oriented fine Pfaffian, positive at this mass. On the fixed finite set of ball links the vectors $P E$ and $P O$ are restrictions of bounded-degree polynomials, since $PS$ is an undivided complementary Pfaffian times the fixed charge matrix. For every fixed exterior, evaluation on the whole ball-link group of any such polynomial equals integration on the open near-identity restriction against a bounded kernel: invert the Gram matrix of a basis of its scalar restrictions on that open set. This matrix is positive definite by analyticity. The same bound for vector norms has constants independent of the output dimension. The entire Wilson weight changes there by at most $e^{12 k\beta}$ when $k$ ball links vary, using six incident faces per link. Thus the good-ball integral of $P(\|O_x\|+\|O_y\|)$ controls its entire integral with loss $C_m e^{C_m\beta}$, including the fixed spatially extensive destination slice.

A derivative of $E$ alone is rational. Apply the finite-degree bound to $PE$ before division. Its one-link Haar $L^1$ derivative costs a degree-dependent constant by convolution with a finite character kernel reproducing the scalar polynomial space. The Wilson conditional weight has maximum to minimum ratio at most $e^{12\beta}$. Moreover
$$
 |\partial\log P|=\tfrac12|\operatorname{Tr}(S\,\partial D_m)|
 \le\frac{\|\partial D_m\|_1}{2m}\le C_m ,
$$
since only the two hopping blocks vary. Thus the integral of $P\|\partial E\|$ is at most $C_m e^{12\beta}$ times that of $P\|E\|$ in the original gauge weight. Normalization by the same partition and spatial translation from $y$ to $x$ now yield, for a destination slice $r$ and source site $x$,
$$
 \mathbb E\|1_rO1_x\|_{\rm HS}
 \le C_m e^{C_m\beta}\,\mathbb E\|1_rE1_x\|_{\rm HS}.
$$
The number of varied links and all constants in this inequality are independent of $r$ and $N$.

**Prescribed physical cut.** Use the magnetic self-source lower bound at $r=N/3-1$ (equally $N/3+1$). It reads only the odd propagator in the second spin trace. The [projected Gram lower bound](positive_mass_ribbon_window.md) applies at this precise neighbor with the [entropy length](positive_mass_curl_entropy.md), giving $\mathbb E\|1_rO1_x\|_{\rm HS}\ge e^{-Mr-o(N)}$ for $M=\log(2593/2592)$. At $\beta=4\log N/K$ the finite-ball loss has logarithm $o(N)$. Equation (2) of the [original numerator projection](chiral_numerator_slice.md) thus gives absolute numerator mass at least $e^{-2Mr-o(N)}$ at the fixed center $N/3$. Its two original sign parts each carry at least $[2\cosh^2(16\beta)]^{-1}$ of that mass. With the fieldwise massive upper bound the two log masses divided by $N$ both tend to $-2M/3$, in their signed vacuum units. The sign of their integrated difference at that cut remains open.
