# E07 exact native s² and w² full spatial quadratic moments
 
Fixed actual dominant h0, complete native tilted32 r and the original Wilson–Majorana marked trace, actual q/r sources not scaled. Grade kinetic s and w separately for their pure quadratic coefficients, suppress q and other kinetic exponent in each. References and Wilson quaternion product are original and unchanged. Two actual linked ports: spatial s is slot1, temporal w slot3. This computes their exact separate k=0 full q/s/w spin2 moments, not a fit or a claim about complete unscaled G.
 
Let v=qvec, y=active svec/wvec, a=active scalar, ST symmetric tracefree part. Source is linear in v; the active adjoint increment has S even and quadratic in y, A odd proportional to a y through its antisymmetric rank-one form. For pure S² and pure A², active orientational representations are even and only spin2 can combine with source spin1 to feed marked spin2 (spin0 cannot; spin4 cannot). Thus actual source tensors are β_SS |y|² ST((v×y)⊗y) and β_AA a² ST((v×y)⊗y). For S×A and A×S, only active spin1/spin3 occur: source rank0/2 from S times A rank1, and the aligned 2×1 m0 coupling to spin2 has exactly zero axis-reversal parity. The two linearly independent allowed spin2 shapes span
    α a|y|² ST(v⊗y) + η a(v·y) ST(y⊗y).
 
Measure the four genuine tensor constants at same exact q0=5/8, active a=9/16, with active axis fixed e2. Use actual q source orientations e1 (orthogonal) and e2 (parallel); q kinetic port inactive in both, so both share the same exact original r/h base. Orthogonal T23 isolates β_SS and β_AA, T12 isolates α; parallel T22 isolates α+η. True crossed probes provide numerical zero controls under the proven representation. The polarization formulas for Pf λ² and mixed SA and literal inverse/marked-product coefficients are those of SECOND-Q; use direct verified interval 60-port solves, 26 exact Lebedev sphere directions ×36 original r points, 936 shared base factors. H-direction spin projection is exact, not least-squares radial extrapolation.
 
Analytic full spatial sum: integrate the uninserted other tilt40 leg in U=q^-1 w s, giving covariance coefficient χ₂(tilt40)/3 with rotated vector part q0 y−a v−v×y. The q-direction Haar average of the literal v-linear tensor times the outer product uses only the cross between q0 y and the linear v terms. Under uniform q direction, ST(v⊗y) squared norm averages to 5|v|²|y|²/9; ST((v×y)⊗y) squared averages to |v|²|y|⁴/3; ST(y⊗y):ST(v⊗y)=(2/3)|y|²(v·y). Thus with common C=(χ₂/3) E_mu24[q0 |v|²] the three exact signed radial columns are:
* SS = −C (2/3) β_SS E_mu40[|y|⁶].
* AA = −C (2/3) β_AA E_mu40[a²|y|⁴].
* SA+AS = −C E_mu40[a²|y|⁴] (10 α+4 η)/9.
 
The cold receipt reports actual strict intervals for both sectors and updates the common signed partial sum of all first-degree plus q², q×s, q×w, s² and w². Sole open quadratic term is s×w. Higher (degree ≥3) native terms remain unrelated to this partial sign. No GPU, no gauge samples, no Git.
 
Replay one CPU:
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B -W error fifth-spin2-square-sw-moments.py ../e07_screw_lowN_true_shared_face/native.py ../legacy
