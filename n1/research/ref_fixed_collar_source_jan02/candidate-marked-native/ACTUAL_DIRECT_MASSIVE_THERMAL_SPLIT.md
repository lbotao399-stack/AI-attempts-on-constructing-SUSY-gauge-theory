# Exact all-mass thermal source split without a vacuum chart

This is a direct finite operator refinement of the native fixed-C
thermal source equation, with the actual #3125 source convention.
It avoids the inverse of any thermal or massful vacuum overlap,
including zeros; no interacting mass gap or selected flow fit is
assumed.

Use the actual real unitary skew J, upper reference grading
Gamma=2Q-I, with J²=-I and J Gamma=Gamma J. The #3125
Charge.source_charge phase gives the actual literal raw mass
matrix in native variables C_mass=J Gamma. Define d_i=takeF_i,
c_i=put_i, L_i=d_i+sum_j J_ij c_j. CAR gives
    {L_i,L_j}=0,
    {d_i,L_j}=J_ji=-J_ij.
The actual raw additive mass operator is
    M= -1/2 sum_{j,k} (J Gamma)_jk L_j L_k,
    v_m=exp(6m N^4) exp(m M) v_T.
It is an exterior quadratic in the original L, not just a
charge2 term. The already derived normal-ordered expression
contains the neutral dg Gamma and both same-type pieces.

For any odd d_i,
  [d_i,L_j L_k]={d_i,L_j} L_k-L_j {d_i,L_k}.
Substitute exact J into this identity. Since
  J^T C_mass=Gamma,   C_mass J=-Gamma,
and Gamma^T=Gamma, the two terms are each (Gamma L)_i.
Thus
    [d_i,M]=-(Gamma L)_i,
    [L_i,M]=0.
No ungraded sign shortcut is used. In particular
    d_i exp(mM)=exp(mM)(d_i-m (Gamma L)_i)
by the exact finite exponential commutator formula, with no
higher commutators. The centered scalar commutes with all.

The original fixed-C heat ket v_T=pairWave(exp(2T H)J) satisfies
the exact thermal split d v_T=P_T L v_T,
P_T=(I+tanh(T H))/2, by the native pair_pull receiver. Therefore,
for every real or complex finite m (including zero-vacuum-chart
points),
    d v_m=(P_T-m Gamma) L v_m,
    J c v_m=(I-P_T+m Gamma) L v_m.
These are exact operator-on-state identities. The massive
matrix P_m=P_T-m Gamma generally is **not** a projector or
positive contraction; neither property is needed by the
actual thermal source-equation proof. It remains paired with
J since Gamma does. The source overlap combination is
    D_Q(P_m)=(I-Q)+Gamma P_m
            =D_T-m I
by Gamma²=I. Keeping the same left reference filled(Q,J)
and same actual source congruence, the original finite
right-SD uniqueness proof gives the massive raw Gaussian
kernel C_target(D_T^literal-m I) for every ordered word.
No determinant or physical sign inverse occurs.

The top coefficient scalar is just as direct. Native
Fock.Pairs.pull gives d pairWave(J)=J c pairWave(J);
since J real and J²=-I,
  L_i^dagger pairWave(J)=(c_i+sum_j J_ij d_j) pairWave(J)=0.
Consequently M^dagger pairWave(J)=0 (all two-factor products
vanish), and
    <pairWave(J),exp(mM) v_T>=<pairWave(J),v_T>
for all complex m, by the finite polynomial and conjugate
linearity in the first slot. The exact massive top coefficient
thus acquires only the scalar exp(6mN^4) in the real centered
source, not a mass-dependent mod-sign or Pfaffian choice.
Combining with the earlier direct thermal top normalization
and actual #3125 fixed all-source phase:
    <filled(Q,J),orderedAction(x) v_m>
      = e^{6mN^4} A_T / massIntegral *
        berezin(gaussian(C_target (D_T^literal-m I)) x).
The same A_T=prod_i (1+exp(2T lambda_i)) is the ORIGINAL
full heat scalar, not a relative or pressure-free source.
Equality is undivided, if desired multiply both sides by
the fixed nonzero massIntegral. No pointwise Pfaffian
positivity is asserted for m≠0. 

This receiver proves the literal real-mass law in the same
actual native heat source independently of the vacuum-coordinate
Riccati solution and its possible apparent poles. To use it in
RG one still needs the genuinely local marked log/price and
the actual real common gauge/wave/mass shooting: a global
exact source identity does not imply those. It is nevertheless
a simple exact test of all local mass conventions and a direct
alternative to a source proof that assumes small m to avoid
a vacuum chart singularity. Native strict replay pending.
