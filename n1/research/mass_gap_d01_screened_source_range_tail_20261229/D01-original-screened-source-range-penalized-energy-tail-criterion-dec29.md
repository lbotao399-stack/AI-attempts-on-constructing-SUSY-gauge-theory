# Actual screened inverse criterion on the source-generated positive range

Research only. Continue exact peer accepted **c61e717b15e520c6221c21c3b5c80bf0cda46958** §§2–4 (full original retained Λ, adaptive τ, fixed q=a/β and quaternion defect line Q). Same actual positive native charge block X=K C^-1 and actual retained adapted rows B=(H_kern,h), where h annihilates the actual kernel. Not a new source row or spectral law. Here H=overlap D†D, and H_pos denotes restriction to the positive-height source-side chirality (plus for displayed orientation); this H is distinct from compulsory kernel row block H_kern. All charge transfer uses the literal unitary C, Γ and actual paired convention of earlier notes. On positive space XX†=H_pos^-1−I by true normal overlap, hence XX†≤H_pos^-1.

## 1. Exact positive finite-rank regularized source covariance

Define C₀=Xh_-^T, A=h_+C₀ and U=C₀(I+A†A)^−1/2 on this original full BΠ. Let L=ran C₀, P_L its orthogonal projector, and T=C₀ C₀† positive on the positive microscopic plus space. Both U and C₀ have exactly L as image because the right factor is invertible. Actual norm h_-≤sqrt(q)P_N yields

       0≤T≤q P_N² H_pos^-1.                                    (1)

Set α=q P_N²>0. Finite SVD of C₀ (or its polar decomposition into L and initial active space) gives exactly

 UU† = T^.5 (I+T^.5 h_+†h_+ T^.5)^−1 T^.5.                    (2)

For proof, write C₀=T^.5 V with V partial coisometry onto L; I+A†A is identity on ker C₀ and under V its inverse on the active input is (I_L+T_L^.5 P_L h_+†h_+ P_L T_L^.5)^−1. The complement on L⊥ is killed by T^.5. Equation (2) is also valid at rank zero (U=0).

For any ε>0 replace T by T_ε=T+εI only in this deterministic numerical identity. It is positive definite, and exact inverse factorization gives (T_ε^-1+h_+†h_+)^-1. By (1), T_ε^-1≥(α H_pos^-1+εI)^−1. Thus inverse Loewner order, adding the same positive h_+†h_+ first, gives

 (T_ε^-1+h_+†h_+)^-1 ≤ ((α H_pos^-1+εI)^−1+h_+†h_+)^-1 .

Let ε↓0, positive matrix square root and ordinary inverse of I+... continuous in (2), and H_pos strictly positive at this fixed finite draw. Hence on the whole positive microscopic chirality,

          UU† ≤ α (H_pos+α h_+†h_+)^-1.                        (3)

This uses no commutation of h_+†h_+ with H_pos or spectral bands. If positive space empty, all responses zero; never divide massless vacuum or invert D on its kernel.

A sharper necessary event retains only the genuine fixed-rank source generated L. On L exact support inverse formula is

 (UU†|_L)^−1 = (T|_L)^−1 + P_L h_+†h_+ P_L |_L.                (4)

Compress the inverse inequality T_ε^-1≥(αH_pos^-1+εI)^−1 to L; since T preserves L the left converges to (T|_L)^−1. Thus (4) ≥ α^-1 (P_L(H_pos+α h_+†h_+)P_L)|_L. Inverting on L gives

 UU†|_L ≤ α ((P_L(H_pos+α h_+†h_+)P_L)|_L)^−1.                (5)

This is NOT the inverse of the ambient matrix compressed to L; the support compression occurs BEFORE inversion. It is valid exactly because T≤αH_pos^-1 was an ambient form bound, then inverse/compress. It does not follow by reversing order of compression and inverse without this argument.

Set λ_L=min Rayleigh value of H_pos+α h_+†h_+ on L (λ_L=∞ if L=0). With r=||UQ||_op and R=√q r,

           R² ≤ q α / λ_L = q² P_N²/λ_L.                      (6)

So on R>z there exists an actual soft vector *in this source-generated range* with penalized squared energy <q² P_N²/z². The concrete W of c61e7… §4 is a paired isometry into L, satisfying individually ||D W||≤qP_N/R and ||h_+W||≤√q/R; this also gives a direct necessary event with at most twice the RHS energy. No rank/volume factor in (6). L depends on the actual inverse and retained row; it is not equal to the native observer row space and its rank≤actual fixed retained minus row count. For nonempty physical kernel the h_+ penalty is only the observer modulo actual compulsory kernel image. No H_kern row penalty has been supplied.

## 2. Exact weighted tail needed

Let ν be the original positive integral weighted by Λ(1+||τ||) on full rank BΠ, zero elsewhere, not refitted (finite mass from prior Λ, Λτ² and Cauchy). Equation (6) gives for any z>0

  ν{R>z} ≤ ν{ λ_L < q² P_N²/z² }.                               (7)

Consequently a sufficient *actual* supplier is a rate ν{λ_L/q² <δ²} ≤P_N δ^(3+ε) for small δ (with some fixed ε>0, and polynomial threshold/reference allowed). Integrating (7) by the layer measure formula yields rapidly small ν[R³1_{R>x_N^M}] for a sufficiently large fixed M, exactly the corrected repeated-line condition c61e7… §2. Or use directly a joint ν negative moment of λ_L/q² of any order >3/2. These are sufficient, not asserted. Actual Probe controls ΛR² and Λτ²R²; it does not establish ν-tail exponent >3. This estimate keeps the true Λ and τ together on the original measure, not independent expectations. The fixed q includes β; no rescaling the original physical low window.

## 3. Why exact prior rough-row geometry does not give (7)

Inspect pinned `rough_row_residual_small_ball.md` **1487097c6b9ce566bbc5971395d982e597bc898e**, and `rough_row_spectral_windows.md` at exact #1324 head 5374aa296fd5413b157016557baf85339395b9c2. The first uses thermal coisometry Q_b, fixed finite-dimensional parameter nets and omitted spatial link derivative tests to prove β Q_b D†(1−P_b)D Q_b†≥cI off exponentially small original p0 or T_b mass. Its own low-vector corollary bounds 1−||Q_b v||² FROM BELOW, i.e. excludes too-close alignment; it gives no lower visibility of unusually soft vectors. Second similarly proves positive weights in fixed INTERIOR microscopic height bands, with negative moments of those weights on the retained shell, and explicitly warns this is not inverse-weight control at zero. These are different thermal row inputs and even if separately matched to current physical B would not give required visibility of L.

The omitted-link net proof applies only to its listed finite uniformly-Lipschitz parameter families (e.g. DQ_b†u−Q_b†v), with true witness-independent tree frames and derivative dominance. Here L=ran Xh_-^T depends singularly on the original inverse, even though dimension is fixed, and W is a normalized adaptive positive-height mode; neither uniform Lipschitz family nor real derivative lower on fixed exterior is established. Source weighting ν is additionally full retained Λ (with τ), not arbitrary earlier p0/T_b source without exact matching. Compact hard-core rare-action estimates from earlier D01 treat true localized modes and restricted finite chart groups, whereas (6) does not establish localization of L's soft vectors. Extended modes and noncompact chart transfer remain. No inference of (7), physical observer high coercivity or U07/U09 grade.
