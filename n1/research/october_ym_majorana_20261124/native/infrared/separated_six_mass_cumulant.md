# Six separated physical mass bilinears in the original native measure

Take either fundamental-admissible native action and the massless adjoint Majorana on the periodic physical torus of side $\ell$. With $N$ fine cells per axis write $a=\ell/N$. Choose six mutually disjoint physical balls of radius below $\ell/4$. In ball $j$ choose a smooth real profile $f_j$ of nonzero integral and transport its gluino to a fixed root within that ball along the straight radial paths. Let $F_j$ denote the resulting physical $L^2$ row with all four spin and three adjoint color components, and $\beta_j=\ell^{-4}(\int f_j)^2$. In the source convention of the [chiral mass moments](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/chiral_pair.md), take
$$
 \Phi_j=\tfrac12(F_j\lambda)^T C P_{\epsilon_j} F_j\lambda,
 \qquad (\epsilon_1,\ldots,\epsilon_6)=(-,-,-,+,+,+).
$$
Here $C$ is charge conjugation and $P_\pm$ are the two chiral projections. The color contraction is at the individual ball root. The six insertions are separately gauge invariant. The two physical limits at every fixed eligible $N$ are
$$
 \lim_{g\downarrow0}\frac{g^3}{\log(1/g)}
     \left\langle\prod_{j=1}^6\Phi_j\right\rangle
  =\frac{36\ell^6}{2\sqrt{2\pi}}\prod_{j=1}^6\beta_j ,
 \qquad
 \lim_{g\downarrow0}g^9
     \left\langle\prod_{j=1}^6\Phi_j\right\rangle_{\rm conn}
  =12\ell^6 K_N^3\prod_{j=1}^6\beta_j .
$$
The positive number $K_N$ is the [regular-flat coefficient for two opposite site masses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/flat_mass_correlation.md#4-the-coefficient) with the physical factor $\ell^2$ removed. There $K_N=(32\sqrt2\pi^{5/2})^{-1}\int_{[0,4\pi)^4}P_N(\alpha)/P_N(0)\,d^4\alpha$, where $P_N$ is the product of the joint gluino and gauge Hessian Fourier factors at the indicated commuting holonomy, and $|K_N-4\sqrt2\pi^{3/2}|\le C e^{-\kappa N}$. At a flat background a corner translation in a linearized plaquette is a covariant shift for its orientation; it commutes with the convolution and preserves its norm. Thus the four-corner Hessian there agrees with the original one, including every shifted Fourier factor in this coefficient.

**Full moment.** The six derivatives in distinct physical mass parameters $t_j$ can be taken in the finite bordered Majorana polynomial. Each derivative brings a factor $a$ in fine Dirac units. On a central flat field the twelve parallel spinors consist of three quaternionic lines of each chirality. On them each $F_j^\dagger P_{\epsilon_j}F_j$ compresses to $\beta_j P_{\epsilon_j}$. Saturating the twelve kernel generators uses all six derivatives. The complementary factor is therefore the original primed weight $\mathcal W_{\rm reg}(I)$. The top coefficient relative to that weight equals
$$
 [t_1\cdots t_6]\,
 a^6(\beta_1 t_1+\beta_2 t_2+\beta_3 t_3)^3
     (\beta_4 t_4+\beta_5 t_5+\beta_6 t_6)^3
 =36a^6\prod_{j=1}^6\beta_j .
$$
All six derivatives have positive joint sign in the Euclidean measure. This coefficient is bounded and continuous throughout the compact real domain at fixed $N$ by the original smooth, finite bordered formula. In each central flat chart put $V=N^4$, $d=9(V-1)$. Integrating along the rank-one commuting cone as in the [twelve-row calculation](finite_rank_probe_commuting_log.md) extracts its central value multiplied by $16\pi^6 V^{-3}g^{d+6}\log(1/g)$ and the common Haar and transverse Gaussian factors. This limit applies also to signed continuous test weights by the same absolute Gaussian majorant. The regular flat complement is $O_N(g^{d+6})$. The vacuum contribution at each center has the same common factors times $32\sqrt2\pi^{13/2}V^{-9/2}\mathcal W_{\rm reg}(I)g^{d+9}$ to leading order. Cancelling gives the first limit.

**Lower moments.** For each opposite pair $i,j$ the two derivatives exactly saturate the two neutral kernel spinors per chirality at a regular flat field. Its normalized neutral section is parallel, has pointwise norm $\ell^{-2}$, and is transported back to its value at the root in each ball. The two compressed mass coefficients are thus $a\beta_i$ and $a\beta_j$. The same regular-flat proof gives
$$
 \lim_{g\downarrow0}g^3\langle\Phi_i\Phi_j\rangle
   =\ell^2 K_N\beta_i\beta_j .
$$
In fact, for any moment of two or four of the six insertions, its source coefficient is smooth at a central field and zero there, since fewer than twelve gluinos cannot saturate the kernel. In the central cone coordinates $r$ (largest constant mode), $Z$ (its six normal variables), and $Y$ (the transverse nonconstant modes), its absolute value is bounded by $C_N(r+|Y|)$ for $|Z|\le c r$. For $r\le\sqrt g$ the central contribution is $O_N(g^{d+6})$ by volume and the transverse Gaussian. Above $\sqrt g$ the normal widths are $g/r,g$ respectively. The absolute contribution through radius $R$ is at most
$$
 C_Ng^{d+6}\int_{\sqrt g}^R(r+g)\frac{dr}{r}
 \le C_Ng^{d+6}\big(R+g\log(1/g)\big).
$$
The complementary central angular region has quartic radial decay and contributes $o_N(g^{d+6})$ with this vanishing test. This both justifies removing the central balls in the opposite-pair integral and bounds every four-insertion normalized moment by $C_Ng^{-3}$. The subregion $r\le\sqrt g$ is itself $o_N(g^{d+6})$ if one uses the same linear vanishing instead of its uniform bound.

For a term with $p$ negative and $q$ positive bilinears, every complementary gluino contraction uses one of each chirality; its remaining zero modes have difference $2(p-q)$. The index $n_- - n_+=4Q$, with $Q$ the integer topological charge, requires $p-q=2Q$. Thus every odd-length block in a cumulant vanishes identically. An equal-chirality pair has $|Q|=1$ and is exponentially small at fixed $N$ after normalization, by $S_g\ge 8\pi^2|Q|$ and bounded source coefficients. For the four-corner action the same lower bound holds because its reconstructed curvature term is unchanged and each extra scalar square is nonnegative.

**Connected moment.** In the moment-cumulant formula the surviving partition sizes are $6$, $4+2$, and $2+2+2$. The first two give zero after multiplication by $g^9$ by the preceding bounds. For a pairing of all six indices to consist solely of opposite chiralities one must choose a bijection between the three negative and the three positive insertions. There are $3!=6$ such choices, each with cumulant coefficient $(-1)^2(3-1)!=2$. All other pairings contain an equal-chirality pair. This gives the second limit, including its sign. Both results use the original physical massless denominator and take weak coupling before refinement. No estimate here controls the same connected moment on the logarithmic bare coupling trajectory.
