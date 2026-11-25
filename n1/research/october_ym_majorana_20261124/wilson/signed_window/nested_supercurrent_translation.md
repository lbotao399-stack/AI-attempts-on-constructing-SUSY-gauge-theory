# The anticommutator of two original supercurrent shells

Take the same Wilson–Majorana thermal law and the same original split supercurrent $S_\mu$ as in [the single-shell contact](mesoscopic_supercurrent_shells.md). Write $Y=g^{-2}F_{12}^aF_{12,a}$ for the local squared spatial clover. Fix $r>0$ and place two copies at the fine sites $0$ and $\lfloor Rr\rfloor e_0$. Center both in the actual ensemble. Choose a smooth compact inner window $\psi$ equal to one near zero and an outer window $\chi$ equal to one on a neighborhood of the entire inner support. Both supports avoid $re_0$. Their gradient supports are mutually separated and separated from the two field positions.

Use the two signed discrete shell operations of the single-shell theorem: on each current link sum its insertion against the negative forward difference of its window. Take the outer odd insertion first, then the inner odd insertion, followed by the two even clovers. Denote the resulting connected correlation with outer spin $\alpha$ and inner spin $\beta$ by $H_{\alpha\beta}(\chi,\psi)$. This includes subtraction of the product of the two-current expectation and the connected clover pair. Here $C$ is the original Majorana charge matrix, with $\bar\lambda=\lambda^T C$. For $m_N\to0$ with $-d_0(\beta)/2\le m_N\le1/2592$, on the common simultaneous mesoscopic sequences of the single-shell theorem,
$$
 R^9[H_{\alpha\beta}(\chi,\psi)+H_{\beta\alpha}(\chi,\psi)]
 \longrightarrow
     -\frac{96}{\pi^4 r^9}(\gamma_0 C^{-1})_{\alpha\beta}.
 \tag{1}
$$
The sum exchanges the two spin labels while keeping their ordered outer and inner windows fixed.

**Single-field variations.** Write $\delta_\alpha$ for the action of one normalized supercurrent window on a centrally enclosed free tangent field. The [single-shell Ward calculation](mesoscopic_supercurrent_shells_review.md) gives in each adjoint color
$$
 \delta_\alpha F_{ij}=(\gamma_i\partial_j\lambda-\gamma_j\partial_i\lambda)_\alpha,
 \qquad
 \delta_\alpha\lambda_\rho
   =-\sum_{\substack{m<n\\\mathrm{coordinate\ planes}}}
      (\Gamma_{mn}C^{-1})_{\alpha\rho}F_{mn},\qquad
 \Gamma_{mn}=\gamma_m\gamma_n .
$$
These use the contact from the distributional Maxwell divergence and the fundamental Dirac solution in the one-current integral. The barred-fermion contact is $-\Gamma_{mn}F_{mn}$, summed over positive planes. The $C^{-1}$ above converts its ordered external variable to the unbarred one.

For fixed Cartesian directions $i,j$, the matrix multiplying $\partial_jF_{mn}$ in the sum of the two orders on $F_{ij}$ is
$$
 -(\Gamma_{mn}C^{-1}\gamma_i^T+
       (\Gamma_{mn}C^{-1}\gamma_i^T)^T)
       =[\Gamma_{mn},\gamma_i]C^{-1}
       =2(\delta_{ni}\gamma_m-\delta_{mi}\gamma_n)C^{-1}.
$$
Here $C\gamma_i C^{-1}=-\gamma_i^T$ and $C^T=-C$. Subtract the term with $i,j$ exchanged. The Abelian Bianchi identity of the tangent curvatures gives
$$
 \{\delta_\alpha,\delta_\beta\}F_{ij}
 =2(\gamma^m C^{-1})_{\alpha\beta}
        (\partial_jF_{mi}-\partial_i F_{mj})
 =-2(\gamma^m C^{-1})_{\alpha\beta}\partial_mF_{ij}.
 \tag{2}
$$
The Cartesian contraction in (2) uses the Euclidean metric; the color slot is untouched. The anticommutator of two odd derivations obeys the ordinary product rule. Thus (2) translates the centered $Y$ with exactly the same coefficient.

The corresponding statement on the unbarred gluino uses its free equation of motion. For clarity it is a finite real-coordinate Clifford identity. In direction $k$ the matrix in the two orders on the gluino, plus $2(\gamma_k C^{-1})_{\alpha\beta}I$, is
$$
 2(\gamma_k C^{-1})_{\alpha\beta}I
 -\sum_{\substack{m<n\\\mathrm{coordinate\ planes}}}
 \left[(\Gamma_{mn}C^{-1})_{\beta\rho}
       (\delta_{kn}\gamma_m-\delta_{km}\gamma_n)_{\alpha s}
        +(\alpha\leftrightarrow\beta)\right]_{\rho s}.
$$
For each symmetric spin pair this matrix equals its value at $k=0$ multiplied on the right by $\gamma_0\gamma_k$. This last equality can be checked exhaustively in the Euclidean representation $\gamma_0=\sigma_3\otimes I$, $\gamma_j=\sigma_2\otimes\sigma_j$ for the three spatial labels, and $C=\gamma_0\gamma_2$. The [exact matrix calculation](verify_nested_supercurrent.py) evaluates all ten spin pairs and four directions over the Gaussian rationals. The proportionality is covariant under spin-basis change and both sides carry the same factor of $C^{-1}$. Summing the resulting expression on $\partial_k\lambda$ annihilates it by the free Dirac equation away from exterior insertions. The two nested actions therefore translate both elementary species, including their ordinary derivatives.

**Correlations and the lattice limit.** In the tangent Wick hierarchy a shell surrounding a Wick polynomial acts on each single leg with its graded sign. In a double contraction of one current with the same central word, the entire current contracts there. The other pairings are independent of its position. The remaining vector kernel is conserved off the center and is homogeneous of degree $-7-h$, where $h\ge0$ counts the derivatives on the two contracted legs. Its flux through an enclosing sphere is independent of the radius by the divergence theorem and scales with radius to the power $-4-h$. It is therefore zero. Higher contractions are absent since the current has two legs. This establishes the single-shell Wick product rule for the two successive windows including derivative fields. Exterior insertions, including the other shell at the first application, are at positive separation. In the order defining $H$, moving the inner current to the left of the odd outer spectator and then acting past that spectator gives two minus signs. The remaining outer action consequently applies $\delta_\alpha\delta_\beta$ to the central word. Testing with the centered $Y$ excludes lower-order vacuum terms.

At time-axis separation the tangent correlation of the two squared clovers is $6/(\pi^4r^8)$, by the two connected pairings and three colors. Its derivative in the central time coordinate is $+48/(\pi^4r^9)$; spatial first derivatives vanish by the coordinate reflections. Substitution into (2) gives (1).

At fixed integer $R$ the signed Wilson moments and all their finite contact subtractions converge by the [original microscopic hierarchy](joint_microscopic_gluino_curvature.md). In the resulting free lattice cumulant there are three across-site curvature propagators and one across-site gluino propagator. On the two compact gradient supports all their separations are bounded below by a positive multiple of $R$. The uniform free asymptotics, including the original two shifted endpoints and covariant clover average, give the limit after multiplication by $R^{15}$. Each discrete shell contributes $R^3$ from counting measure and its first difference, hence the $R^9$ in (1). A common diagonal follows by requiring at stage $j$ absolute errors below $e^{-j^2}$ on all fixed local-word arrays in $[-j^2,j^2]^4$ of degree at most $j$, and taking $L_N\le\sqrt N$. Any fixed windows and separated positions eventually fit the box for all $R\le L_N$. These are genuine fluctuating-measure insertions at physical length $\ell R/N\to0$. Construction of the spatially integrated charges and the physical anticommutator on the interacting Hilbert space remains open.
