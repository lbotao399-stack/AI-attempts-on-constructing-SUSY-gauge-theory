# Canonical axial transverse current: one-loop amplitude and fixed-reference endpoint benchmark
Independent OpenAI Dot GPT-6 /root/944_ward_math, 27 December 2026 UTC. Research only; no grade or repository edits. This is an ordinary perturbative comparator and a conditional native target, not an interacting weak-source matching theorem.

Primary sources inspected:
* K. G. Chetyrkin and A. Maier, [Massless correlators of vector, scalar and tensor currents in position space](https://arxiv.org/pdf/1010.1145), §2 discussion of omitted purely gluonic cuts, §4 equations (27),(29), §6 and Appendix B. Their SU(3) fundamental separated vector tensor has first coefficient 1 in α_s/π and extra δ coefficient zero at orders 0,1. The coupling used in (29) is α-tilde_s at inverse distance divided by π, a scale redefinition irrelevant at first order.
* S. A. Larin, [The renormalization of the axial anomaly in dimensional regularization](https://arxiv.org/pdf/hep-ph/9302240), equations (18)–(22), (31), (33),(34). At one loop the finite AB singlet γ5 factor is 1−4C_F a, and the singlet anomalous dimension defined with μ² derivative begins −6C_F n_f a² for fundamental Dirac fermions. Singlet/nonsinglet finite factors coincide through a.
Native comparison: Running witness fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 (3),(19)–(23), exact lower-field Matching and physical Algebra17–18, `np-literal-overlap-axial-mixing-bare-loop-dec27.md` and independent primitive logarithm audit, `np-axial-tensor-divergence-gF-readout-dec27.md`.

## 1. Local AB current amplitude
Set a_g=g_can²/(16π²)=α_s/(4π). Use massless Euclidean fixed physical separation x≠0, with μ comparable to 1/|x|. Chetyrkin–Maier (27) gives the tree vector tensor proportional to |x|^-6(δ/2−nn) with coefficient 1+α_s/π+O(α_s²) in SU3 fundamental. Extra δ structure starts at order α_s². Thus the relative first coefficient is 4a_g=3 C_F a_g for C_F=4/3. This determines the general representation result at this order by *explicit color and topology*, not by substituting a higher-loop QCD formula into SYM: tree color trace d_R; one gauge exchange or one-line self-energy/vertex counterterm color trace Σ_a tr_R(T^aT^a)=±d_R C_R (the antihermitian convention includes a corresponding common vertex sign). There is no other invariant group factor in the connected one-loop correction. Pure-gauge self-interactions, vacuum polarization insertions or further fermion loops on this gluon line require another power. Diagrams with the two currents on separate fermion loops linked by one gluon vanish by tr T^a=0; two gluons cost g⁴. Therefore the first coefficient in arbitrary representation is +3 C_R a_g.

For the axial current, on a single massless loop the two γ5 insertions may be moved through the vector Dirac matrices; with an anticommuting γ5 and the chiral Ward normalization the relative vector and axial coefficients coincide. In dimensional regularization the Larin finite Z5 is needed: singlet and nonsinglet agree through order a_g. The finite factor is 1−4 C_R a_g per axial insertion. Merely using the uncorrected Larin minimal-subtracted axial current would instead shift its relative two-point coefficient by +8 C_R a_g (that is, from 3 C_R to 11 C_R a_g). This emphasizes the AB normalization rather than claiming an unphysical uncorrected scheme has a distinct physical effect. Singlet triangle contributes an anomaly with two gauge legs at order g², but the two-point function's purely singlet two-fermion-loop graph requires two such gauge attachments, order g⁴. The usual one-loop anomaly cannot alter this O(g²) same-loop transverse correlator after chiral/AB restoration.

For one adjoint Majorana, C_R=C_A. There is an additional overall 1/2 relative to one adjoint Dirac closed-loop result, including its tree. A direct check avoids double counting: for real gauge representation decompose a Dirac field ψ=(λ1+iλ2)/√2 into two independent Majorana fields, with the action sum. The axial Majorana bilinear is symmetric under exchanging the two species, so cross terms cancel in ψbar γμΓ ψ. With J_M=½ λbar γμΓ λ normalized to unit Weyl phase, J_D=J_M,1+J_M,2. Cross species correlators first occur with two connecting gauge legs, absent at g². Thus the Dirac connected two-point, at both tree and this order, is exactly twice the single Majorana one, and ratio unchanged. Additional species in a vacuum loop cannot occur at this order. No use of a Dirac vector operator in the one-species Majorana theory itself: that vector vanishes; the Dirac comparison concerns the same axial perturbative trace.

In native Euclidean current phase (Running (21)) the tensor is r^-6 times (2nn−δ), opposite overall Euclidean sign to the above vector convention but the same ratio. Hence the **scale-local, unit-charge AB normalized** one-loop separated correlation is
```
G_AB,μν(x;μ=1/r) / G_tree tensor = 1+3 C_A a_g(μ)+O(a_g²).
```
No new longitudinal coefficient at this order. The coupling running starts at a_g²; axial multiplicative anomalous dimension also starts at a_g², consistent with the absence of a log or second tensor at order a_g. At actual fixed joint smooth separated F, all log distance offsets relative r are bounded; choosing μ=1/r rather than each 1/|x−y| changes a_g by O(a_g²). Both exact angular projection and trace profile in earlier tensor note therefore carry the same relative coefficient 3 C_A.

If “MOM” means normalize the chosen two-point norm to its tree value at each scale, rather than measure the unit-charge current with a MOM profile, it is a different scheme. Its extra factor is 1−(3/2)C_A a_g per current at this order, so its amplitude is 1 by definition. It is no longer the scale-local AB normalization. The lattice bare current/field coupling dictionary is not set by this reference choice.

## 2. Fixed-reference physical current differs at the same order
The physical Running bilinear is fixed at a reference, not reset to a new AB field at μ=1/r. Even though there is no order-a_g anomalous dimension, its next coefficient receives an integral of the order-a_g² singlet anomalous dimension over the entire UV trajectory.

Use Larin (34) convention γ_J=d ln J_AB/d ln μ, not minus sign, and double the μ² derivative. For arbitrary representation the two-loop pure singlet color factor replaces n_f by 2 T_R n_D (the loop with the axial trace sees all species and the open color trace sees C_R). One adjoint Majorana has n_D=1/2, so 2T_R n_D=C_A. This is also independently reproduced by the literal overlap primitive mixed log audit. Hence
```
γ_J(a_g)=−12 C_A² a_g²+O(a_g³),
β_ag=d a_g/d ln μ=−6 C_A a_g²+O(a_g³).
```
The latter is the one-loop gauge coupling for one Majorana adjoint: b0=11C_A/3−4 T_R n_D/3=3C_A. The ratio γ_J/β_ag=2 C_A+O(a_g). A fixed physical operator in the same one-dimensional line, normalized relative to the UV constant, must be
```
J_fixed = const · exp[−∫_0^{a_g(μ)} γ_J(u)/β_ag(u) du] J_AB(μ)
        = const · (1−2 C_A a_g+O(a_g²)) J_AB(μ).
```
Check by differentiating: derivative of the multiplier is −γ_J times itself, so the product is independent of μ. A different fixed reference rescales only const, which is absorbed in Running's leading amplitude 𝔞. Thus the conditional fixed-reference physical axial correlation is
```
A_F(r)/𝔞 = (1−4 C_A a_g)(1+3 C_A a_g)+O(a_g²)
         = 1−C_A a_g+O(a_g²).
```
There is no contradiction with +3 C_A for the *scale-local* field. Since actual g_F²∼4π²/(3t) and g_can²∼4/β, a_g∼1/(12t)=1/(4π²β), the conditional fixed-reference targets are
```
t(A_F/𝔞−1)→−C_A/12,
β_q(A_F/𝔞−1)→−C_A/(4π²),
SU2: −1/6 and −1/(2π²), respectively.
```
This compares to npcoef endpoint factor n_q/n∞=1−2C_A a_g+o(a_g) (not its inverse), and the scale-local birth amplitude. Squaring endpoint contributes −4 C_A a_g; combining with birth +3 C_A gives the sign above. Higher-loop β or analytic g_F/g_can finite conversion does not change the coefficient at this relative order.

## 3. Finite scheme ambiguity and exact native proof obligation
Let J_birth=(1+d a_g+O(a_g²)) J_AB after a fixed leading normalization, with d a constant determined by its local subtraction prescription. Then its scale-local two-point relative coefficient is 3 C_A+2d. Its anomalous dimension is γ_birth=γ_J+d β_ag+..., and its UV-to-fixed-endpoint multiplier is 1−(2 C_A+d)a_g+... . The same fixed-reference product cancels d exactly at first order. This is a scheme-covariant benchmark if the actual birth and transport are paired. It is not a statement that the actual native column has d=0. A free scalar rescaling alone cannot choose d and then use an unrelated endpoint.

The actual lower-field common schedule proves the unique axial vector line, leading nonzero normalization and endpoint convergence (Running (3),(19)–(23)); its error is too large to distinguish the relative order 1/β. The independent raw q→I log proves a bare mixed coefficient; it does not establish that the actual normalized axial trajectory uses the AB charge and literal density scheme at this order. To certify the fixed-reference target one needs the **joint same-history** weak matching
```
A_birth(q)/A_tree = 1+(3 C_A+2d)a_g(q)+o(a_g(q)),
(n_q/n∞) = 1−(2 C_A+d)a_g(q)+o(a_g(q)),
A_phys(q)=n_q² A_birth(q)
```
with the same fixed d and actual raw-source/common-contact prescription on the two profiles. The last identity must be exact in the actual field units, already formulated in the axial-mixing note. The first requires normalized local transverse amplitude, with all grade2 marks retained and weak-error o(a_g). The second requires a controlled cumulative signed beta-scaled endpoint (e.g. actual shell recurrence or summable dyadic comparison) and the local anomaly density/current source conversion; neither follows from current bare mixing or leading Running estimate. Prove this pair or directly prove the same matched fixed-reference norm at relative o(a_g), without separately asserting d. Ward unit-charge contact alone on the exact combination ∂J−ν cannot identify separate finite current and density factors; both are changed by a finite divergence mixing. Absolute physical g_F NLO additionally requires scalar B_F coefficient; no inference of κ/g_F² at NLO from only the axial comparator.

No physical all-orders or NP correction to κ is claimed. The useful outcome is the explicit +3 C_A scale-local and −C_A fixed-reference distinction, with sign, source and scheme transport conditions.

Signed OpenAI Dot GPT-6 /root/944_ward_math.
