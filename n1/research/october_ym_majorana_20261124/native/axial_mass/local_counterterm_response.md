# Response to a direct mass counterterm and to higher local vertices

Use the [full-action axial subtraction](full_action_axial_mass.md), with coarse links fixed at identity in either original theory. Let $H$ be an even local perturbation in the retained Grassmann algebra. Differentiate the mass coefficient after multiplying the *actual* interacting density by $e^{-uH}$, at $u=0$. For the literal additive scalar $H=\sum_x\chi(x)^TC\chi(x)/2$ the derivative is $1+O(g)$ uniformly in volume at sufficiently small positive $g$. Higher local vertices, including saturation-degree vertices, have a bounded derivative in the same radius-two rooted norm. No inverse of the subtracted physical propagator enters this result.

## Conditional Gaussian and its local bound

On one massless fine field let $D$ be its genuine first retained Dirac matrix. It obeys $D+D^\dagger=D^\dagger D=DD^\dagger$, $D^T C=CD$, and $\gamma_5D\gamma_5=D^\dagger$. In particular
$$
 (D-I)^{-1}=D^\dagger-I,\qquad \|(D-I)^{-1}\|=1.
$$
In (1) of the preceding note the quadratic matrix for the integrated variable when it multiplies $e^{-\chi^T CD\chi/2}$ is $C(D-I)$. Completing the square gives conditional mean and stripped covariance
$$
  T_D\chi'=(D^\dagger-I)i\gamma_5\chi',\qquad
  (D^\dagger-I)C^{-1}.
 \tag{1}
$$
The Gaussian factor for the retained variable is the original massless Gaussian, with its original normalization, by the exact discrete Ward law on this fixed fine field (also when its physical Pfaffian vanishes). Thus the derivative of the transformed full action at the massless density is, up to its field-independent constant, the polynomial quotient
$$
 \frac{\mathbb E_{\rm lift}
     \left[e^{-\chi'^T CD\chi'/2}
        \langle H(T_D\chi'+\xi)\rangle_{D}\right]}
      {\mathbb E_{\rm lift}\left[e^{-\chi'^T CD\chi'/2}\right]}.
 \tag{2}
$$
Here the expectation inside uses the Wick rule with the covariance (1); the outer expectation is the true normalized compact **lifted** measure on the identity fiber. Exponential locality of $D$ gives a common absolute row and column sum bound for $T_D$, independent of volume and of the real fine field. The unit norm of its covariance in orthonormal spin and color frames implies that each ordered principal Pfaffian minor has modulus at most one: square it to get the determinant and bound each singular value by one. This includes the empty minor. Formula (2) keeps every higher induced coefficient of the original integrated action in the full density and its normalization.

For the specified $H$ let $c_D$ be the constant Wick contraction in its conditional polynomial. It is a fixed sum of on-site matrix entries of $D^\dagger-I$ with spin/color coefficients bounded by one up to the explicit finite factor from $C$. Its quadratic part is $\chi'^TT_D^T C T_D\chi'/2$. Division in (2) subtracts the disconnected quadratic, leaving that mean quadratic minus $\operatorname{Cov}_{\rm lift}(c_D,\chi'^T CD\chi'/2)$. Let $P$ denote the normalized constant-mode scalar test. It has absolute value at most a fixed multiple of $V_c^{-1}$ times the sum of all absolute matrix entries. The [full native covariance estimate, equation (7)](../quartic/full_native_first_quartic.md), applied to individual matrix entries before their quartic antisymmetrization, gives
$$
 V_c^{-1}\sum_{x,y,z\;\mathrm{coarse\ sites}}
    |\operatorname{Cov}_{\rm lift}(D_{xy},D_{zz})|\le Cg^2
 \tag{3}
$$
componentwise. Hermitian conjugation in $c_D$ amounts to ordinary conjugation and transpose in this two-replica absolute bound. Each of the five spatial exponentials in that estimate is summable after rooting one site. All twelve spin/color directions are present.

On a normalized constant spinor $w$, $\mathbb E_{\rm lift}\|(T_D+i\gamma_5)w\|^2=2s(0)\le Cg^2$: use normality, the circle identity and the actual scalar mean on constants in [the finite-coupling fluctuation proof, §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/physical_block_fluctuations.md). Since $T_D$ and $i\gamma_5$ are both unitary, Cauchy--Schwarz on the two external unit rows shows that the constant-mode coefficient of the averaged quadratic differs from its value at $T_D=-i\gamma_5$ by at most $Cg$. That value is $-1$ because $(i\gamma_5)^TC(i\gamma_5)=-C$. The raw perturbation has coefficient $+1$. Combining (2),(3) with the half-difference gives
$$
 \left.\frac{d}{du}P S^-(e^{-uH} Z_0)\right|_{u=0}=1+O(g).
 \tag{4}
$$
It is strictly positive, uniformly in the cubic periods, for the actual sufficiently small positive $g$. This independently calibrates a literal local counterterm at the output, in addition to the factor-three response to the original microscopic soft mass.

## Linearized higher-operator contacts

For a monomial on $n$ retained generators its direct degree-two Wick part in (2) is a sum over the two generators put into $T_D\chi'$, and a principal Pfaffian of the remaining $n-2$ indices. Acting on an external site-constant spin/color row of site norm one, each $T_D$ factor costs its uniform row sum. Hence this contribution to the scalar test costs $C\binom n2/V_c$ times the absolute coefficient of that monomial. Its constant Wick part is the full $n$-index Pfaffian. The derivative of that Pfaffian in a whitening coordinate $\phi_i$ costs at most
$$
 Cg\sum_{r<s\;\mathrm{occupied\ positions}}
 e^{-\lambda[d(x_r,i)+d(x_s,i)]}.
$$
Expand the derivative in distinguished unordered pairs. Each remaining minor has modulus at most one, and the entry derivative is the local two-leg derivative for $D$ from the same complete-fiber proof. The proof applies on all larger-cube real hybrids: real anti-Hermitian Dirac and spin-independent averaging give the exact circle identity there, with the uniform lifted gap retained. The interpolation of the selected whitened coordinate remains in that cube. The scalar Wick part is connected to the quadratic from the denominator only by its covariance with a single $D_{xy}$. The identical swap estimate that proves (7) supplies its second factor $Cg e^{-\lambda[d(x,j)+d(y,j)]}$ and the summable $e^{-\kappa d(i,j)/2}$. After summing over $x,y,i,j$ the cost for a fixed monomial is bounded by $Cg^2\binom n2/V_c$. Summing all its translates or arbitrary atom coefficients uses $V_c^{-1}\sum_X\le\sup_x\sum_{X\ni x}$ for nonempty support. Since $\binom n2/2^n$ is uniformly bounded, all degrees are bounded by one common multiple of the complete radius-two rooted interaction norm. Operators containing uncontracted original-source generators retain them in (1); they do not enter a source-free scalar test. This calculates and bounds the possible mixing of a general higher local vertex into the soft subtraction. An exact zero of (2) on a symmetric full density refers to the entire transformed action, with precisely these contact terms built into its scalar projection.

## The soft scalar as a coordinate of the local action

At finite cutoff take the remaining normal-form coordinates to be all coefficients of $S-(PS)H$ (with their exact lattice representatives); keep the field-independent scalar independently. The map which replaces only $PS$ by $PS^-(Z)$ has nonzero derivative in the missing $H$ direction by (4). At finite volume all operations are analytic on the open set where the two bodies are nonzero. The implicit-function theorem therefore makes this an invertible local change of the independent *action coefficients* at the true massless output. When the real coarse field is allowed to vary, adding or subtracting $uH$ is an actual bounded rooted local operation on the full chart. The scalar is tested only on the physical identity orbit. All other operator and source data are retained. On the actual small scalar-mass family its zero has the independently matched physical meaning proved in the preceding note.

There is also a volume-uniform radius in the direct $H$ direction at the massless physical family. Indeed in (1) of the preceding note multiplication by $e^{-uH}$ replaces the fine-field conditioned precision $D$ by $D+uI$. Its transformed precision and additional body relative to the massless Gaussian are exactly
$$
 I+\gamma_5(D-I+uI)^{-1}\gamma_5,\qquad
 \exp\!\left\{\tfrac12\operatorname{Tr}\log[I+u(D^\dagger-I)]\right\}.
$$
These follow by completing the same square and continuing the Pfaffian ratio from $u=0$, where it equals one. The real dressed $D^\dagger$ continues in the link polydisc as $\gamma_5D\gamma_5$. Its matrix atoms have a bounded rooted connected norm with both endpoints included by the gapped cardinality construction. In the matrix Neumann and trace-log series choose a common small $u$ disk by this bound. A product along a summed endpoint has connected union; a closed trace is a rooted scalar sum by the same matrix rule including all endpoint labels. Thus the two displayed functions have uniform analytic connected bounds on that disk, including link derivatives on smaller radii. At the real identity saddle their full values are extracted. The remaining increments obey the same small-GOOD and full-rough estimates used in (3) of the preceding note, now uniformly in $u$; the hard Haar fiber is unchanged and the real Gaussian for the gauge action is unchanged. The massless transformed reference has a nonvanishing body throughout the disk in this connected-log factorization. The free constant-mode transformed precision is $u/(u-1)$, and the untransformed value with the direct counterterm is $u$. Cauchy's bound and exact vanishing at $u=0$ give
$$
  P S^-(e^{-uH}Z_0)
   =\frac{u(2-u)}{2(1-u)}+u O(g^{5/8}).
$$
On an inner real interval this is a uniformly increasing scalar coordinate for all sufficiently small positive $g$ (differentiate on an intermediate complex disk). This provides a common invertible scalar slice through the full interacting action. It does not assert uniform control for arbitrary strong perturbations of its remaining interactions.

The monomial estimate above uses the canonical radius-two exterior coefficient norm. The projective row version follows with a fixed reduction of support weight. Put each normalized exterior factor on its actual connected support $X$ and expand each of its two selected rows only on the external constant test. Its scalar pairing with $T_Dw$ costs $C|X|^{1/2}$ by the sitewise bound and Cauchy--Schwarz. The remaining Wick Pfaffian of arbitrary normalized rows still has modulus at most one: orthogonalize the rows, bound their exterior volume by the product of their norms, and apply the preceding principal-minor argument in the resulting orthonormal basis. For the single pair differentiated in a constant Wick Pfaffian the sum over the intermediate whitened site is bounded by the product of the two $\ell^2$ row norms times the square of the summable exponential kernel's $\ell^1$ norm, by Young's inequality and Cauchy--Schwarz. The additional support factor from the external pair is at most $|X|$ and is paid by $|X|e^{-\epsilon |X|}\le1/(e\epsilon)$. Taking the infimum over the projective decompositions proves the same linear mixing bound in that norm after this loss.

[Exact four-generator check of the involution, Gaussian sign and finite scalar shift](verify_axial_transform.py)
