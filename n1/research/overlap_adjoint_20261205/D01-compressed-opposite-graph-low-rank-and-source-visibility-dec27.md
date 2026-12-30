# Positive local-occupation detection of the actual low spectral rank, with interference separated

Signed OpenAI Dot /root/944_ward_math, 27 Dec 2026. Complementary to 947scope's D01-local-auxiliary-occupation-ratio-via-actual-site-birth-dec27.md (intermediate RAW auxiliary paired coordinate rows, original p0 denominator), and D01-2-actual-scope-and-positive-ultraviolet-subtracted-low-susceptibility-dec27.md. New deterministic and annealed conditional implication using the actual source coefficients, not free spectral counting. No grade or claim that the required frame visibility is already proved.

## 1. Original positive local source law

Work on the literal invertible massless overlap sector with original normalized p0 weight. K=D^{-1}−1 is odd anti-Hermitian; K maps each low spectral Weyl space to its opposite. Retain actual finite or admissibly sparse auxiliary paired coordinate rows at level t, with their native gauge-dependent spin-blind transport B_+,B_- from fine plus/minus space to the chosen finite observed rows. They may have original local strength factors incorporated. Put A=B_+ K B_-† (the fixed charge intertwiner changes only unitary paired coordinates). By Square(1) the P0-weighted squared entries of this opposite block, counted in complete quaternionic pairs with the original partner, are positive coefficients of the actual undivided source polynomial. The coefficient for one plus and one minus paired occupation is precisely p0 times the squared quaternionic block entry. Singular fields have the nonnegative full coefficient, never divided by p0. Summing these positive terms, the local occupation ratio theorem of 947scope gives

E_0 ||A||_F² ≤ C (Z_{I,s}/Z_0) s_min^{-2} =: M_{I,N}

where s_min is the minimum of the unabsorbed strength factors and the fixed complex/quaternionic trace conversion is included once. If strength factors have already been absorbed in B, the s_min^{-2} is omitted. At a fixed finite terminal set t,d, the right side is cutoff independent by that theorem's fixed-t strengths; for growing adaptive I it is not, absent its actual sparse-root and admissible-weight control. This is the original normalized measure, not the invariant whole occupation lambda law.

## 2. Deterministic low-rank criterion immune to distinct-height signed interference

Let q_0<1/2, P_pm the actual spectral projections onto 0<|D|≤q_0 on the two Weyl spaces. On a specified same-history event G_N assume both of the following, with a positive scale b_N (which may be a cutoff-dependent actual wave norm):
(i) ||B_pm||≤C sqrt(b_N);
(ii) on the ENTIRE corresponding P_pm space, ||B_pm u||≥c sqrt(b_N)||u||.
The latter is a simultaneous lower frame, not merely lower visibility of each single eigenvector. Both frame ends and the full low subspace matter; no probabilistic independence is assumed.

Decompose A=A_L+A_H, with A_L=B_+ P_+ K P_- B_-† and A_H on the complement. By (i) and the exact singular values S(lambda)=sqrt(1−lambda²)/lambda, ||A_H||≤C² b_N/q_0. By thin polar factorization of the two restricted B maps and their positive minimum singular values in (ii), every nonzero singular value of A_L satisfies
s_j(A_L)≥c² b_N s_j(P_+ K P_-).
Indeed in the polar decompositions the two positive square roots are invertible on the finite low spaces and have inverse norm ≤1/(c sqrt(b_N)); apply the usual singular-value product inequality, or the min-max principle, to these inverse maps. The low K block is one-to-one on its full nonzero low eigenspaces and maps them bijectively by odd chirality. For q≤q_0, let n_N(q) be the complex rank of 0<|D|≤q on one Weyl space. Then for j≤n_N(q), s_j(A_L)≥(sqrt(3)c²/2) b_N/q. Weyl's additive singular-value inequality gives
s_j(A)≥s_j(A_L)−||A_H|| ≥ c' b_N/q
for q≤eta q_0, where eta>0 is a fixed constant depending only on c,C and c'=sqrt(3)c²/4, for example choose eta≤sqrt(3)c²/(4C²). Hence the exact pointwise **rank detection bound**
1_G n_N(q) ≤ (q/(c' b_N))² ||A||_F².
There is no signed low/intermediate cancellation assumption: the larger low subspace is processed as one block, and only the uniformly bounded high complement can cancel it.

Integrating over the actual original p0 law yields
E_0[1_G n_N(q)] ≤ C (q/b_N)² M_{I,N}.
In particular at q_0=a Lambda, q=a delta, if M_{I,N}(a/b_N)²≤C uniformly on the actual cutoff trajectory, then the **well-visible** physical low rank and the probability that it is nonempty are O(delta²). This is a genuine low-energy source-law consequence of the local occupation estimate conditional on the frame. It excludes the zero atom on this event. It does not address complement G^c.

Caution: a terminal fixed wave row is often B≈sqrt(a) times a nontrivial accumulated scalar wave. The proof retains b_N exactly. One cannot silently set b_N=a or use the subpower estimate of a/b_N as a uniform bound. The exact local occupation strength and wave product are part of M_{I,N}(a/b_N)². If using physically rescaled rows B/sqrt(w_N), the corresponding occupation source coefficients must be rescaled too.

## 3. Why individual eigenvector visibility or a local projection-column defect cannot replace (ii)

A minimal exact counterexample: low opposite-Weyl block K_{+-}=diag(s,−s), s>0, with K_{-+}=−K_{+-}†, zero high part. Then D=(1+K)^{-1} obeys literal half-GW and Gamma Hermiticity; duplicate the paired coordinates to respect quaternionic symmetry. Let both B_±=(1,1)/sqrt(2). Every individual low basis eigenvector has row norm 1/sqrt(2) at both ends, yet B_+ K B_-†=0. The full frame has a null direction, and the two low heights cancel exactly. Small local column norms of a projection defect likewise permit coherent delocalized modes invisible to the finite retained rows. This shows why the frame condition must be an actual collective lower bound on the low subspace or a controlled replacement by adaptive retained rows, with their original physical source-law cost. Merely proving large overlap with each test eigenvector separately, or scalar variance of a diagonal density, is insufficient.

## 4. Consequence for a physical current on the well-visible event

Let v_N be the actual normalized curvature/current source row (not an auxiliary substitute). Suppose on G_N its low component satisfies ||P_{≤q0} v_N||²≤C a H_N² for a nonnegative, same-history source amplitude H_N. A bounded H_N suffices; e.g. this would follow from a controlled reconstruction of the physical low source as B_t† of a uniformly bounded terminal current coefficient with b_N/a bounded, including the actual residual. We do not assume this follows from an integrated current Column identity.

For the smaller window q=a delta,
V^G_v(q)=E_0[1_G ||P_{≤q} v_N||²] ≤ C a E_0[H_N² 1_G 1_{n_N(q)>0}]
≤ C a (q/b_N)² E_0[1_G H_N² ||A||_F²].
Thus a uniform original **source-weighted** bound (a/b_N)² E_0[1_G H_N² ||A||_F²] proves V^G_v(a delta)≤C a delta², stronger than the visibility exponent 1+sigma needed for absolute sharp-band variation O(delta) on good histories. If only E_0 H_N^{2p} is bounded for p>2, Holder with the rank probability of §2 gives V^G_v≤C a delta^{2(1−1/p)}, still a positive sharp-band exponent 1−2/p. A bounded source amplitude uses the unweighted occupation theorem directly; a general gauge-adaptive H_N requires the actual paired source-weighted variant with no multiplication of independent probability estimates.

For the complement of G_N, the needed statement is exactly E_0[1_{G^c}||P_{≤a delta}v_N||²]≤C a delta^{1+sigma} (or an independently integrated absolute low-band estimate). A small vacuum probability of G^c cannot be multiplied by an unconditioned current moment. The recent all-good output W4 variance, conditional depth tail and local projection-defect mgf help control the construction of G but do not by themselves imply joint lower frame or current visibility on its complement. The local occupation theorem removes an extensive normalization obstacle in this conditional reduction; it does not prove the needed physical source transfer.

This explicitly isolates two concrete remaining suppliers: (a) actual both-chirality frame/reconstructibility at one fixed physical upper band q0=a Lambda, or sparse adaptive replacement with original local paired weights; (b) actual current low projection amplitude on that event plus source-weighted bad complement and wave normalization. It is a stronger reduction than bounding a signed compressed matrix coefficient in a fixed height, and is compatible with the original opposite-Weyl physical window. No D01.2 grade.


## 5. A form-level sufficient lower-frame lemma for the native high-complement route

The simultaneous lower frame (ii) can be reduced to two deterministic estimates on the actual normalized retained row space, rather than diagonalizing the low modes. Let R be the orthogonal projection onto ran B†, in each Weyl sector. Suppose B has nonzero singular values between c_B sqrt(b_N) and C_B sqrt(b_N) on this row space. Let gamma_N>0 satisfy
||D y||≥gamma_N ||y|| for y∈ker B, and
||D z||≤C_0 gamma_N ||z|| for z∈ran B†.
Equivalently one may use the quadratic form of D†D with the same constant factors. The second estimate is essential: the high-complement lower gap alone gives only a lower frame proportional to gamma_N, which vanishes at physical scale. For x in the full spectral subspace |D|≤q_0, write x=z+y with z=Rx. Then
gamma_N ||y|| ≤||D y||≤q_0||x||+C_0 gamma_N||z||.
Using ||y||≥||x||−||z|| gives
||z||≥[(1−q_0/gamma_N)/(1+C_0)]||x||.
At q_0≤gamma_N/2 this gives ||Bx||≥c_B sqrt(b_N)||x||/[2(1+C_0)], simultaneously for every low combination. This applies separately to the two Weyl sectors (D itself need not preserve them, only D†D). No exact spectral matching or commutation with R is assumed.

On compatible histories, the actual smooth fourfold auxiliary transfer may be suited to the upper ||D R||≤C gamma_N estimate; the lower complement gap is the precise high-Schur/Poincare supplier under investigation. For a fixed physical retained scale a_t, the required gamma_N is of order a_N/a_t, not a fixed lattice gap. Additional adaptive defect rows need both conditions; simply making the high kernel smaller can destroy the upper smooth-row bound, although arbitrary bounded well-conditioned defect rows may instead be treated as a separate finite-rank contribution in the rank detection argument. Neither estimate is asserted here on all rough original histories. This is an algebraic bridge between the native high-complement construction and the actual collective spectral frame condition, with the missing upper smooth-column estimate stated explicitly.


## 6. Better high-Schur frame criterion not requiring an absolute smooth-column bound

For rough covariant rows the absolute upper ||D R||=O(gamma_N) in §5 may be unnecessarily strong. Set H_phys=Gamma D, selfadjoint with H_phys²=D†D. The auxiliary R and Q=1−R commute with Gamma (real spin-blind). Suppose the actual compressed high block Q H_phys Q on Q-space is invertible with ||(Q H_phys Q)^{-1}||≤gamma_N^{-1}, and its *relative* coupling satisfies
||(Q H_phys Q)^{-1} Q H_phys R||≤C_graph.
No assertion of ||H_phys R||=O(gamma_N) is needed. For x in the full low physical subspace with ||H_phys x||≤q0||x||, solve the high component:
Qx=(Q H_phys Q)^{-1} Q H_phys x−(Q H_phys Q)^{-1} Q H_phys R x.
Therefore ||Qx||≤(q0/gamma_N)||x||+C_graph||Rx||, and the same triangle argument as §5 gives ||Rx||≥(1−q0/gamma_N)||x||/(1+C_graph). The row-space frame estimate follows uniformly on the whole low subspace, and since R commutes chirality this also gives both restricted Weyl frames needed in §2. This is closer to the actual compatible rectangular **open-end/Schur graph** estimates than demanding that the retained basis itself has small D energy; large high-noise components may cancel within the relative inverse. A full high block gap for H_phys and the relative coupling bound on the same actual (possibly adaptively enlarged) row space are substantive conditions, not follows from locality of D or bounded overlap projections. A gap merely on the quadratic norm of D|ker B, without a compressed H inverse, is not the condition of this second route. The two sufficient criteria are alternatives. Neither yet pays the physical p0 rough complement, but both avoid distinct-height signed interference once supplied.


## 7. The corrected native compatible telescope supplies the actual collective frame on its precise domain

Use only the **explicit corrigendum** of D01-compatible-terminal-fixed-row-graph-telescope-dec27.md (prior S H=I is false). At actual compatible unintegrated graphs from N to fixed observing level s, with the strengthened full end products and exact actual row B=B_{s,N}, the corrected identity is
X_N = h B X_N + R_complete,
R_complete=(I−hB)D + h Pi_{s,-+} p†,
Bh=Pi_{s,--}, not I. The source is exact Rectangular(6)–(8), blob 99ccc444c8cc938df7160bc6f07061d8c77ef898. Under precisely that note's sharp full end hypotheses, ||h||≤C sqrt(a_s/a), ||B||≤C sqrt(a/a_s), ||R_complete||≤C a_s/a, including the last bounded occupied block correction. All constants on a compatible revealed chain are the original same-history constants, not a C^N estimate.

For every unit vector x in one Weyl side of the full fine low subspace |D|≤a Lambda, the exact singular-value relation for X_N gives x=X_N u with ||u||≤C a Lambda. (If x is a linear combination of low singular vectors, use the inverse on that full subspace; the worst inverse singular value is still bounded by C a Lambda.) Thus
||x−h Bx||≤||R_complete||||u||≤C a_s Lambda.
Choose fixed physical Lambda>0 small enough that C a_s Lambda≤1/2. Then ||B x||≥1/(2||h||)≥c sqrt(a/a_s). This proves the frame (ii) on the ENTIRE low subspace; it does not need Bh=I, a reverse oblique angle, or identification of coarse X_s with coarse physical D. Repeat with the opposite Weyl/full conjugate graph and actual opposite rows. Together with ||B|| upper bound it proves (i) with b_N=a/a_s under the same **sharp** normalization hypothesis. No additional compressed-H gap or D R estimate is required in this particular compatible telescope route: the graph identity already supplies a collective frame.

Combining with §2 and the actual local occupation ratio at fixed s,d gives
E_0[1_{G_compatible} n_N(a delta)]≤C_{s,d} delta²
for delta below the fixed eta Lambda, conditional on the corrected sharp end bounds on G_compatible. This is an actual p0-normalized low-rank statement on that event (all source positivity and determinant normalizers kept), not merely deterministic Weyl counting on a good field. The complement, sharp full-product proof, and physical curvature-current low amplitude remain open. In particular ||x−hBx||=O(a_s Lambda) alone does not bound the overlap with v_N having large UV norm; estimating its low amplitude needs the source-weighted reconstruction/noise cancellation. This argument uses the **corrected** telescope and does not revive the false earlier oblique projector claim.
