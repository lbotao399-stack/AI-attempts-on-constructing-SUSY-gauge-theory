# Actual chosen positive block Majorana noise and literal Schur source

The author's `Paper.Grassmann.gaussianOn(M)` is the finite exponential of **+½ θᵀMθ**. The contact Gaussian `Paper.Block.kernel` is instead the explicit matrix for λᵀC Dλ−(σ−λ)ᵀC(σ−λ): its fine block is C(D−1). The mathematical accretive quadratic theorem for D+Q*Q is **not** an identification with that contact Gaussian, and Step06's `blockGluino` pushforward is deterministic. The following is a precise *chosen* positive blocking Gaussian that uses the proved accretive form; its introduction into the complete RG must be specified.

Let η be the coarse Grassmann field, λ fine, Q the literal real spin-preserving blockGluino, C_f,C_c the fixed fine/coarse charge matrices. Exact Qᵀ C_c=C_f Q† (real color coefficients, spin identity). Choose the normalized noise kernel

    exp[+½(η−Qλ)ᵀ C_c(η−Qλ)] / Z_c,
    Z_c=∫dη exp(+½ηᵀC_cη) ≠0,

using the existing `gaussian_both` nonzero constant and Berezin translation (in the combined algebra a triangular determinant-one shear). This choice is different from the previous local contact σ variable. Integrating out η returns 1 for every λ, so it preserves the original fine functional exactly as a normalized extension. Its coarse functional is the noisy pushforward, not identical to the deterministic one on all coincident insertions.

Together with the literal original fine λ Gaussian +½λᵀ C_f D λ, the joint skew matrix in order (λ,η) is

    M = [ A              −Qᵀ C_c
          −C_c Q           C_c ],
    A = C_f D + QᵀC_c Q = C_f K_f,  K_f=D+Q†Q.

Both off-diagonal signs are minus: since Grassmann generators anticommute and C_c is skew, the two cross terms add. A is invertible by the actual accretivity and C_f invertible. The triangular shear R=[[I,−A⁻¹ B],[0,I]], B=−Qᵀ C_c, has detR=1, and exact skew block congruence gives

    RᵀMR = diag(A, S),    S=C_c−C_c Q A⁻¹ Qᵀ C_c
                                 =C_c(I−Q K_f⁻¹ Q†).

The existing author's `gaussian_subst`/Berezin determinant-one rule and graded product (quadratic elements central) yield

    ∫dλ gaussianOn(M)(λ,η)
       = [∫dλ gaussianOn(A)(λ)] gaussianOn(S)(η),

with the fixed ordered orientation of the two Grassmann exterior factors. For this formula the partial integral over λ is invariant under λ→λ−A⁻¹Bη (generator translation and η held); equivalently build rectangular partial integral from exterior decomposition and verify the top fine coefficient. The exact fine normalization is a constant times the native unnormalized Pf(C_f K_f); the constant cancels against Pf(C_f) in its normalized branch. The peer-checked accretive homotopy gives exp[½Σ_x w_x(K_f)] for that normalized branch, with genuine bounded local marked site terms. This pays the algebraic Gaussian integration for the chosen positive kernel, not the interaction correction.

An actual Step08 proof must fix how this normalized noise variable feeds the subsequent RG history and the local operator insertion source. A deterministic pushforward can be recovered by finite inverse Gaussian Wick convolution (on the finite Grassmann algebra the noise polynomial is invertible), but its effect on coincident terms and uniform charged/marked source norms needs the actual proof. Do not silently substitute the negative contact kernel, which instead has D−Q†Q, or claim a bare equality D+Q†Q for Step06 deterministic pushforward. Positive quadratic control, exact finite Schur integration, and nonlinear/source RG transfer are distinct statements.

### Exact deterministic-source recovery by opposite normalized noises (peer clarification 16:31)
The literal Q has disjoint 81-site rows with factor1/9 and real unitary color transport, so QQᵀ=I on coarse fields (including spin). For the fixed invertible skew C and Gaussian `+½ξᵀAξ`, normalized Grassmann characteristic is exp(+½ JᵀA⁻¹J) with external odd source ordered as Jᵀξ. Indeed for A=[[0,m],[-m,0]], the top coefficient of exp(mξ₁ξ₂+J₁ξ₁+J₂ξ₂) is m−J₁J₂, so its normalized characteristic is 1−J₁J₂/m, exactly exp(+½JᵀA⁻¹J). A=+C and A=−C therefore give inverse characteristics. Since Q intertwines C and QQᵀ=I, the negative fine contact noise projected by Q has exactly the negative coarse covariance; its convolution with independent positive coarse noise is the identity on every finite coarse Grassmann polynomial (all positive-degree noise moments vanish by the finite characteristic polynomial). More generally on raw λ, the positive normalized coarse noise used in the accretive Schur block can be undone by a fixed negative coarse Gaussian Wick/convolution operator on the output observables:

    F(Qλ) = E_{−,c} E_{+,c} F(Qλ+ζ_+ + ζ_-).

Both are finite normalized Gaussian operators, with no bare-field dependent scalar or further source divisor. Thus the **deterministic Step06 source readout** can be represented as a positive noisy block density plus an explicit inverse-noise source operator. Actual source-dependent RG iteration must carry that operator and prove the required uniform marked/source estimates (not erase it or equate the accretive kernel with the negative contact matrix). This is a direct algebraic way to square the positive fluctuation gap with the original deterministic pullback, rather than claiming a bare equality of Gaussian actions. Peer Cold2 independently confirmed the sign/covariance distinction and is formalizing this exact noise identity.

16:42 correction independently checked by Cold2 and root: with h=½JᵀC_c⁻¹J the raw noisy source P₊=e^(+h)P and the negatively centered source P₋=e^(−h)P; recover deterministic raw as e^(−h)P₊ and centered as e^(−2h)P₊. Gaussian block matrices and two-contact inverse identity unchanged. Fixed external-source ordering is essential; if using the author's `Average.partialIntegral` pairing, check the odd-word parity convention explicitly. The earlier incorrect sign is superseded by this explicit two-generator computation.