# Actual opposite-Cartan-color predictor mixed jet on the E-mirror first-step Fourier probe

Primary November PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, §7.1 literal minimizing frames, inverse coordinate-path mean and nearest quaternion mean, §8.7 analytic germ. Same actual Cartan background and first-step axis Fourier mode as the reviewed E-mirror parallel-color note. This computes one **nonparallel-color** mixed predictor derivative, not the corresponding complete stationary h_E exchange.

Fix unit anticommuting imaginary quaternions e,v and w=e×v. Hold the origin-rooted centered patch D of odd side n, identical translated patches at neighboring roots, and take the exact fine logarithmic fields
\[
 a_0(x)=\epsilon a x_1 e+\eta u(x_1)v,\qquad a_3(x)=\epsilon d x_2 e,\quad a_1=a_2=0 .
\]
For the original E probe a=d=−b/L², b=t_s/4 in angular coarse units. u is the true fine linear stationary transverse Fourier mode for the first Wilson step, or any fixed function of x1 in the finite algebra below. It may be complex after analytic continuation of real jets. The fields are independent of directions 0 and 3. The chosen background fine affine field is the exact matched classical one; the input direction here is the flat linear stationary wave, not the unknown fully curved stationary response.

## 1. Explicit original minimizing-frame mixed jet

Use the exact normalized mean-zero representative of the frames on D before root normalization. Write its logarithm through the needed order
\[
 h_x=\exp[\epsilon A_x e+\eta B_x v+\epsilon\eta C_x w+\cdots].
\]
Because η is transverse and the background Cartan, there is no pure ε² logarithmic term (inversion of the Abelian affine field changes the sign of the frame angle). Let μ_D be the one-coordinate uniform second moment on D and \(\bar u=|D_1|^{-1}\sum_{z_1\in D_1}u(z_1)\). The actual nearest-point equation \(h_x=\operatorname{unit}(|D|^{-1}\sum_z\mathrm{av}_\pi\,h_zU_{xz,\pi}^{-1})\) yields
\[
 A_x=(a x_0x_1+d x_3x_2)/2,\quad
 B_x=x_0(u(x_1)+\bar u)/2,\quad
 C_x=(a/2)\mu_D\bar u x_1-(d/6)x_0x_3x_2\bar u .
\]
Here all three means over D and all three values at the root vanish, so the rooted normalization contributes no correction at εη.

Proof with the actual ordered paths: a path from x to z has P0=a(z0−x0)t1, P3=d(z3−x3)t2, R=(z0−x0)u(t1), where t1=z1 if direction 1 precedes 0, otherwise x1; t2=z2 if direction 2 precedes 3, otherwise x2. Its first-order Lie coefficients are (P0+P3)e and Rv, while the εη imaginary coefficient is σP3R w, σ=+ if 3 precedes 0, − otherwise. Each direction-0 segment is the exponential of a single constant linear Lie argument, so no such mixed imaginary contribution resides within it. In the nearest-point equation the order-ε and order-η mean-zero identities give A_x,B_x as above. At εη the real normalization has no contribution because the two colors are orthogonal, and the imaginary coefficient is
\[
 C_x=-E_{z,\pi}[\sigma P_3R+A_zR-B_z(P_0+P_3)] .
\]
The z0,z3 means give x0x3 for the first product, μ_D for \(z_0(z_0−x_0)\), and zero for terms with an independent single z3 or z0. Among the 24 orders the signed count σ with t2=x2,t1=x1 is zero; with t2=x2,t1=z1 it is four. The first product thus gives \(-d x_0x_3x_2\bar u/6\). The remaining difference of averages reduces to \((a/2)\mu_D \bar u x_1\): half the orders have t1=x1 and half t1=z1, and the mean of z1 is zero. This is the literal ordered quaternion frame calculation, not an Abelian approximation. An independent small algebra fixture enumerates every x,z and all24 orders on a centered three-site-per-axis array for a=2,d=3,u(x)=x²+x+1 and gives exact PASS81; that array is an arithmetic test of the identity, not the actual large patch.

## 2. Exact opposite-color bond derivative through ε²

For coarse direction0 at the root, adjacent patches and fields are translated identically along 0, so the two actual frames coincide and each sample is the conjugated straight line \(h_x\exp(\epsilon Ue+\eta Vv)h_x^{-1}\), U=L a x1, V=L u(x1). This differs crucially from the commuting frame cancellation. The rotated logarithm's order εη term is \(2(AV-BU)w\); order ε²η term is \([2CU-2A(AV-BU)]v\), using the adjoint expansion and [e,v]=2w. Converting the exponential to its imaginary quaternion adds \(-U²Vv/6\) at ε²η. The actual output at η=0 is the identity coarse bond on this root background. Its weighted nearest-group tangent in η is the mean imaginary derivative divided by the mean cos(εU), because the pure Cartan angle samples have even centered marginal and the transverse component has zero scalar derivative. The first background coefficient has odd x0 or x3 and vanishes.

Writing s=E_w Y² for the one-coordinate smoothing second moment, μ=E_w u(Y), m=E_w Y²u(Y), and using product weights, the coefficient of ε² in the direction-v derivative of the actual Q0 is
\[
 J_2=L a²\mu_D\bar u s+ (La²/2)\bar u s²-(Ld²/2)s²\mu
        -(L³a²/6)m+(L³a²/2)s\mu .
\]
This follows by inserting the explicit A,B,C and taking the independent moments: E(C U)=(La²/2)μ_D \bar u s; \(E[A(AV-BU)]=-(La²/4)\bar u s²+(Ld²/4)s²\mu\); the last term comes from the scalar denominator. A genuine root-frame cross variation is present, with μ_D inherited from the *actual patch size*. It would be missing from an ungauged phase-only predictor approximation.

For the fine left-exponential tangent used in the stationary Hessian, the logarithmic source coordinates have the BCH corrections −εη a x1u w and −(ε²η/3)a²x1²u v. The first-background Q0 derivative vanishes for every transverse profile depending only on x1 (the same odd x0/x3 calculation, also for w), so the first correction contributes no ε² term. The second is read at flat with the exact mean L. Consequently
\[
 J_{2,\mathrm{left}}=J_2-(La²/3)m .
\]
The missing coefficient at order εη from the BCH transformed profile may be retained if computing the full J1; it is not claimed zero by this ε² conversion.

## 3. Exact actual patch evaluation
Use the same literal L3,J6,κ1 structural first-step mode p1=π/2, u the preceding independently accepted fine stationary linear Fourier sum with its three aliases. Choose the primary patch side (2J+6)L rounded up to odd n=55, so μ_D=(55²−1)/12=252; the actual weight has s=4. For κ1 and a=d=−b/9, exact Q(sqrt3) arithmetic for the even final moments of the complex Fourier mode gives directed rational intervals:
\[
 J_2/b²\in(0.1925291314,0.1925291315),\quad
 J_{2,\mathrm{left}}/b²\in(0.1926345588,0.1926345589).
\]
The checker uses exact rational coefficients of sqrt3, finite original convolution weights and exact patch sums. The full associated tangent also has the literal linear derivative \(L\mu=m_{\rm earlier}=GK\). The large μ_D term is an actual response of these minimizing frames, not evidence of a large physical covariance term: the complete original stationary H, coupled other bond and fine rows, and proper gauge covariant projection may cancel it. It is one actual charged-color entry of the matrix-free J(B) direction and a nonzero generated opposite-color derivative on an original source-relevant wave. No evaluation of its H^-1 contraction, of the cubic exchange, of all higher inherited levels or of the physical paired-source coefficient is claimed.

## Independent audit
944_ward_math: narrow ACCEPT mixed opposite-Cartan frame jet. Actual quaternion nearest mean expansion cross imaginary −E[σP3R+A_zR−B_zP], color orthogonal cross scalar vanishes, centered mean/root corrections vanish. Adjoint conjugation εη=2(AV−BU)w and ε²η=2CU−2A(AV−BU) signs correct; exp imaginary −U²V/6 and scalar mean cos yield final +L³a² s μ/2. Left BCH gives −εη a x u w and −ε²η a²x²u v/3; first response at order ε vanishes by odd x0/x3. Independent exact Qsqrt3 PASS2. No full J/H contraction or physical h_E.
