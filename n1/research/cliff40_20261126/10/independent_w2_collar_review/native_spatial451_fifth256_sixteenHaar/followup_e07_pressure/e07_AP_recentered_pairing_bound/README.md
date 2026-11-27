# Rigorous recentered pair residual below 128 nats, native temporal heat kept separate

Original N6 beta8 spatial, zero bare mass. The previous source-centering proof gives common S1=∫v_W F00 dHaar, (S1/m0)^6<10^63, and a sufficient residual+heat budget ≈224.5013 nats. Here the paired residual at K0 is bounded uniformly in the true law, not estimated from frozen fields; actual temporal coupling K8 remains a separate unmeasured requirement.

## Exact static Gaussian trace using native Nambu/AP characteristic identity

At any actual spatial field let M=(4B)^-1, A=M^-1, P native skew pairing, A_s=A+P†MP, 
   S = [[A_s,P†M],[MP,M]],  H=[[A,P†],[P,−A]],
and G=F/F00. The positive CAR conjugation S has reciprocal ordered canonical spectrum (s_i,s_i^-1), s_i≥1. Finite positive Gaussian diagonalization follows by choosing an orthonormal CAR eigenbasis paired by the conjugation involution and using its finite Fock implementer. The geometric mean of Fock eigenvalues of F is det B sqrt(det M), since the pair factors are unipotent and Γ(M) multiplies each one-particle eigenvalue through half of the 2^q occupation patterns. Original F00=det B sqrt(det M det A_s) hence geo mean of G is (det A_s)^-1/2. Therefore
   Tr_F G^6 = det(I+S^6)^1/2 / det(A_s)^3.
Equivalently by the native Nambu characteristic relation for D_λ=diag(λ I,−λ^-1 I),
   det(S−λ I)=det M · λ^q · det(H−D_λ).
To see, multiply H−D_λ on the right by diag(I,λI), on the left by diag(I,M), then add P† times the lower row to the upper row. Since q=1296 is even, det H=det(A_s)/det M. The product over six AP roots λ^6=−1 (whose product=1) gives the exact formula
   Tr_F G^6 = [∏_{λ^6=−1} det(I−H^-1 D_λ)]^1/2
with positive real value (moduli may be used before taking logs). This is just a static Fock matrix identity with AP power6, not the original multi-slice gauge trace.

## Uniform finite second/fourth covariant moment bound

Pair λ and −λ; D_−λ=−D_λ. Set E_λ=H^-1 D_λ for each one of the three pairs. Log determinant inequality
   log|det(I−C)| ≤ −Re Tr C + (1/2)||C||²_F
follows from log matrix ≤matrix−I after squaring I−C. Apply with C=E_λ² and factor 1/2 for Fock trace. Write H^-1=[[Y,Q],[Q†,−W]], where Y=A_s^-1, Q=Y P† M, W Hermitian. The second trace is Tr E_λ²=λ² Tr(Y²)+λ^-2 Tr(W²)−2||Q||²_F. The 3 values λ² sum to zero, as do their inverses, so exact cancellation leaves 3||Q||²_F. Remainder ≤(3/4)||H^-1||_4^4 by Schatten Holder and D_λ unitary. No log series needed near possible unit norm.

For L=M^1/2 P M^1/2, Q=M^1/2 (I+L†L)^-1 L† M^1/2. Middle singular values σ/(1+σ²)≤1/2, and Holder gives ||Q||²_F≤(1/4)Tr M². Write H^-1=diag(M^1/2,M^1/2) J diag(M^1/2,M^1/2), J=[[I,L†],[L,−I]]^-1 of norm≤1. Holder gives ||H^-1||_4^4≤2Tr M⁴. Each true covariant return diagonal of M^k is bounded in norm by the actual free N6 return via positive Neumann binomial path coefficients and unitary adjoint path products; no commutation of covariant shifts. Hence the exact rational checker with 1296 modes bounds
   log Tr_F G^6 ≤ (3/4)Tr M² + (3/2)Tr M⁴
      ≤ 207876924121728692003/1626489726481620000
      ≈127.807093237 <128.
This holds for every gauge field and retains the true F00 normalization (not ground normalization guessed separately). No onsite singlet counting penalty needed.

## Original physical K0 endpoint and remaining exact budget

With gauge-constant K0, physical onsite singlet projector P_sing, and matched probability π1=v_W F00/S1, the true positive AP compressed transfer normalized by S1 is E_π1 P_sing G P_sing. Schatten-6 norm convexity and compression of positive G imply
   Z_total(K0,P1)/S1^6 = ||E_π1 P_sing G P_sing||_6^6 ≤ sup_U Tr_F G^6 < exp(128).
Thus the remaining sufficient original full temporal log-pressure is **Δ_heat <96.501326048... nats** using conservative128, per original temporal plaquette coupling integral excess <.0248203 (3888 plaquettes). Equivalently true normalized whole path total AP pressure criterion from previous exact homotopy. The actual Δ_heat remains neither bounded nor estimated; this does not close G1. No swapping sectors, no freeze, no sampling, GPU, or publication.

Numerical separate controls: native 2592-Nambu eigensolver across deterministic and pre-existing historical replay N6 t0 has same normalized full Fock log traces 31.80053 and 46.08303 nats, within uniform bound. Both held-field diagnostics, not used in proof. Replay python -B -W error check.py; optional native.py [pinned archive NPY] with 2 CPU/BLAS threads.
