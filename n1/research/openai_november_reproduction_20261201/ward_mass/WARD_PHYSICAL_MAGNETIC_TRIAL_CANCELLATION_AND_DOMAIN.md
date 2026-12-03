# Electric cancellation for symmetric physical test pairs and inverse-transfer domain repair

For the [native propagated-current variational gate](WARD_NATIVE_PROPAGATED_CURRENT_VARIATIONAL_GATE.md), the electric leaf alone can be removed from a **symmetrized test pair**, not from the Ward observable or its norm. In the original padded source factorization strip the same outer positive \(M_g\) factors. The scalar kinetic kernel \(K(U,V)\) is symmetric; an oriented electric leaf kernel \(K_f(U,V)\) is skew. For the same local coherent Fock insertion \(A_H\), the two paired past/future contributions \(K_f A_H K+K A_H K_f\) define a kernel in the frozen Fock basis that changes sign when the exterior link arguments \(U,V\) are swapped (no transpose of \(A_H\) is made). In particular it vanishes on \(U=V\). The stripped magnetic kernel \(K A_B K\) instead is symmetric in these link arguments. The individual spin/reflection signs remain those of the original native combined source; this comparison concerns link-argument symmetry in the specified paired leaf basis.

Use trial wavefunctions \(M_g^{-1}f(U)w\) and \(M_g^{-1}g(U)z\) with real gauge-invariant scalar \(f,g\) and fixed local gauge-singlet Fock vectors \(w,z\). Sum the same fixed Fock pairing after swapping \(f\) and \(g\). This cancels the electric part exactly and retains the magnetic part. An individual trial need not show this cancellation, and a useful lower bound requires an actual nonzero magnetic overlap in those physical states (not shown).

There is also a domain issue: these bare trials need not lie in \(T^{-1/2}\) because native kinetic inverse Peter–Weyl coefficients grow rapidly. The bounded physical smoothing \(R_\eta=T(T+\eta)^{-1}\) maps any physical vector into the inverse form domain and obeys
\[
 \|T^{-1/2}R_\eta\|^2\le1/(4\eta),\qquad R_\eta\to I\ \text{strongly as }\eta\downarrow0
\]
for injective finite-cutoff \(T\). The current matrix element drift for two trials is bounded by
\[
 \|J_\chi\|\big(\|\psi-R_\eta\psi\|\|\xi\|
                    +\|\psi\|\|\xi-R_\eta\xi\|\big),
\]
with exact tails \(\|\eta(T+\eta)^{-1}\psi\|\), and the same bound for the swapped pair. Thus a measured/pinned magnetic overlap with quantitative tails would survive domain repair and could meet the native inverse-form test. Qualitative density alone cannot give the exponential-area scale required for the heavy Ward comparison. No such \(h\) or tails have been certified.
