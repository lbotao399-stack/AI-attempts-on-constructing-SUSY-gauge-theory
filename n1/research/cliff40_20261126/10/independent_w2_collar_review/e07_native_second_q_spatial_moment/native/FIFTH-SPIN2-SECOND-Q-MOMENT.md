# E07 exact second-q kinetic parity and signed full spatial moment
 
Same actual native Wilson–Majorana q/r marked midpoint and dominant h0 as FIFTH-SPIN2-FIRST-Q-MOMENT. Let λq,λs,λw formally grade the original kinetic link blocks (do not scale original q/r source or Wilson law). Work coefficient λq² with λs,λw exponent zero. It is a genuine coefficient of the literal native cofactor, not a new model or complete physical spin2 result.
 
Split original Δ_q into S=(Δ+Δ^T)/2 and A=(Δ−Δ^T)/2 on its native 12 slots. At fixed q0 and reversal of qvec, S stays invariant and A changes sign, while B0 magnetic source changes sign. With all other active q,s,w kinetic blocks suppressed except these insertions, exact global color covariance after full original r integration yields spin2 tensor axial in qvec. Such a rank-two tensor is invariant under its axis reversal, so **every monomial with an even number of A insertions vanishes identically in h spin2**. In second order this eliminates S² AND A² exactly, not just trace or evaluation at a point. The mixed SA,AS pieces are the only surviving second-q sector. S is quadratic in qvec and A is q0 times qvec; by homogeneity and covariance the entire surviving tensor must be
    T_q^(2)(q)=γ₂ q0(1−q0²)(qvec qvec^T−||qvec||² I/3).
Only this mixed term is evaluated as physical nonzero. Exterior degree rank≤8 gives q-only kinetic degree ≤4; even-A terms at those orders are also ruled out, but mixed q/s/w cases do not have this axial reversal selection.
 
Actual 144 directed r×h polar cells use previous pinned original base. For M0=I+Δ0K set Y=M0^-1 D K and X1=M0^-1 D(R−KX0). Native inverse λ² coefficient X2=−Y X1; native positive-reference Pf λ² factor p2=(Tr Y)²/8−Tr(Y²)/4. Real traces follow from the original paired projectors and gamma5-Hermiticity for real colour blocks. The literal marked λ² coefficient includes Pf0 times O2+p1 O1+p2 O0 with p1=Tr Y/2. Independently form the bilinear mixed p2 and X2 by polarization, and verify it intersects the all-Δq interval. Directed numerical controls for S² and A² enclose the proven exact zero. No finite difference of nearly cancelling large determinants.
 
For the actual complete spatial bare reference moment at k=0, let V=w s be central and U=q^-1V. Exact V traceless second isotropic tensor coefficient is χ₂(tilt40)²/9 and contraction with the axial q source gives
    E[Uvec^T T_q^(2) Uvec] = γ₂ (2χ₂²/27) E_{mu24}[q0(1−q0²)^3].
This gives the exact same original-reference whole q/s/w signed second Taylor column, and direct comparison with sealed first-q receipt. Other native mixed and higher terms remain uncontrolled and may reverse any partial sum. No claimed full sign.
 
Replay one CPU here (no GPU or Git):
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B -W error fifth-spin2-second-q-moment.py ../e07_screw_lowN_true_shared_face/native.py ../legacy
