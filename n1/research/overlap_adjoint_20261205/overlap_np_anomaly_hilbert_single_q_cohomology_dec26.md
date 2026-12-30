# Physical Hilbert single-charge cohomology of the anti-chiral scalar, conditional on the anomaly spectral bound

26 December 2026 UTC. Operator Li Botao; OpenAI Dot. Research-only. Same selected original e=0 massless all-axis AP SU(2) adjoint physical representation, with common low-field current source. This is a Hilbert-space cohomology result; it is not an assertion of a local operator primitive, local chiral ring multiplication, or a new differential on a formal loop spectral sequence.

Use pinned Cone d62c681a43badce702f3eccd0bf1cf00f0b3b70a Theorem3 (28)–(30), original Algebra 5d6e73239bb2937d3225e85794f27910c7446791 (13),(14),(33), and the companion anomaly-spectral proof overlap_np_anomaly_excludes_chiral_lightcone_dec26.md, particularly (4)–(8). This result depends on the same physical sector and nonzero anomaly hypothesis, not on a general assertion that e=0 in every theory. Let Q denote a unit spinor combination of physical undotted charges. Then Q²=0 on the common energy domain, its adjoint is physical, and

    {Q,Q*}=a A_n,    A_n=H+n·P≥0, |n|=1.

Let P₀ be the joint translation-invariant projection (H=0 by forward cone). Let χ=[barφ(h)] be the state of the anti-chiral scalar at a compact smooth positive-time smearing. It is Q-closed, because q_α barφ=0, QΩ=0, and the physical charge acts by the same local Ward flux on the common domain. The same holds for every chosen n. We are considering a vector made from the smeared operator, not an unbounded local field as an operator on every Hilbert vector.

## 1. Reduced versus unreduced Hilbert cohomology

For a closed Hilbert differential Q, the reduced cohomology ker Q / closure(im Q), restricted to the relevant closed complex, is represented by harmonic vectors ker Q∩ker Q*. In the pinned common-domain charge realization, harmonic states lie in the zero eigenspace of A_n; this can be proved directly by joint spectral regularization using the charge energy identity, avoiding any assumption of bounded Q. Conversely the zero spectral subspace of A_n consists of such harmonic vectors: on bounded-energy projections both Q and Q* norms vanish by (28), and closedness extends to the subspace. Q and Q* strongly commute with the joint spectral projections, using Q(1+H)^−1/2 bounded and commuting with translation unitaries. On an arbitrary vector in both domains, spectral energy truncation passes this norm identity to each bounded Borel window. Thus `ker A_n` is exactly the harmonic subspace (including any exceptional null ray E=|p|>0 with n·p=−E and vacuum).

The anomaly spectral bound says the chiral scalar state χ carries no spectral mass on the nonzero light cone. In particular projection onto this exceptional null ray is zero. Its harmonic projection is precisely P₀χ. Therefore the reduced Hilbert single-Q class of χ is its zero-energy condensate vector; excited components cannot contribute. This conclusion needs no separate infrared inverse mass estimate.

## 2. Actual Hilbert exactness of the excited scalar component

The stronger inverse-mass consequence (8) of the spectral argument, in the same Lorentz-covariant scalar Källén–Lehmann representation, supplies a true (not merely reduced) Hilbert primitive for the excited state.

Write χ_exc=(1−P₀)χ, and μ its joint momentum measure. The zero-null-shell result ensures A_n>0 on this state's spectral support. We claim

    I_n = ∫ (a A_n(p))^−1 dμ(p) <∞.                       (1)

Split E≥ε and 0<E<ε for any fixed positive ε. In the high-energy region, A_n(p)≥λ_−=E−|p| and λ_+=E+|p|≥ε. The already proved estimate ∫ λ_+²/λ_− dμ_χ<∞ yields I_n(high)≤(a ε²)^−1∫ λ_+²/λ_− dμ_χ, finite. No ultraviolet polynomial-growth assumption is needed for this half.

In the low-energy region, nonzero p has s=E²−|p|²>0 almost everywhere by the no-null result. A_n^-1=(E−n·p)/(E²−(n·p)²)≤2E/s. The nonvacuum scalar Källén–Lehmann representation gives dμ_χ=|h̃(E,p)|² dρ_sc(s) d³p/(2E), where h̃ is the Laplace–Fourier smearing. It is uniformly bounded on E≤ε, |p|≤ε. The low-energy integral is bounded above by

    const(h,ε,a) ∫_(0,ε²] dρ_sc(s)/s,

which is finite by companion (8) for sufficiently small ε. The momentum ball has finite volume and the 2E cancels. This argument needs only the scalar Lorentz-invariant measure at small invariant masses; it does not rely on a mass gap. Possible discrete massive levels are included.

Define increasing bounded joint windows B_N={E≤N, a A_n≥1/N} on the nonzero spectrum, and set χ_N=Π(B_N)χ_exc. On these windows all charge products are defined on the energy-smooth domain. Use

    η_N=Q^*(a A_n)^−1 χ_N.

Since Qχ_N=0 and Q commutes with translations, the physical anticommutator gives Qη_N=χ_N. Also

    ||η_N||²=⟨(a A_n)^−1χ_N, Q Q^*(a A_n)^−1χ_N⟩
             =∫_{B_N}(a A_n)^−1 dμ.

For differences of the windows the same identity shows η_N Cauchy by (1). Therefore η=lim η_N lies in D(Q) by closedness and satisfies

    Q η=χ_exc.                                                   (2)

Thus the excited scalar state is **actually Hilbert Q-exact**, not just in the closure of im Q, provided the inherited Lorentz-scalar inverse-mass moment used above is available. The primitive is a nonlocal spectral inverse; no assertion that it can be realized by an ordinary local field polynomial or by a perturbative local operator expansion. Since the anti-chiral scalar is closed under both undotted charges, the same argument applies to every fixed spinor orientation n; the primitives can differ with n. No claim of simultaneous two-charge exactness is required.

For the unreduced vector-space cohomology defined with the common closed Q complex, this particular state therefore has exactly the class of P₀χ. If the selected vacuum sector has a nonzero condensate projection for φ,barφ then this class is nontrivial. If P₀χ=0, the entire smeared state is Q-exact in this Hilbert complex, even though a local polynomial or separated field class may be nonexact. In the symmetry-invariant mixed vacuum the norm of P₀χ is set by the neutral condensate second moment (not simply the square of the one-point average); use the earlier conditional clustered-sector and moment diagnostics. This result does not establish that projection nonzero or zero.

## 3. Meaning for quantum fortuity

This is a mathematically separate notion from classical gauge-invariant polynomial jet cohomology and from the formal g-adic quantum complex. The current anomaly gives exact local complementary derivative primitives at a fixed physical coupling, while the spectral bound and global supercharge give a Hilbert primitive for *excited scalar states* under inverse-mass integrability. Neither statement licenses declaring the local anti-chiral bottom exact, constructing a local nonperturbative product, or determining a perturbative page number. In particular an inverse of H+n·P is a nonlocal operation, so it does not constitute a local quantum preimage of barφ. It is a concrete, scheme-independent-on-states physical consequence of the same anomaly; a nonzero condensate remains an independent nonperturbative question.

This gives an operational physical diagnostic: determine the P₀ component from long Euclidean time projection with the pinned positive norm and actual source. The complementary local derivative is already exact by Eq(33), but the Hilbert primitive and vacuum classification do not require numerical inversion of a near-zero spectral operator. No mass gap, thermal or finite-lattice identity, neutral curvature-square κ correction, or score change is claimed.


## 4. Exact range criterion and a useful contrast with reduced cohomology

On the old physical Hilbert complex the closed extension still has Q²=0: for η∈D(Q), truncate by bounded-energy Π_N. Spectral commutation implies QΠ_Nη=Π_NQη, and Π_Nη is in the common D∞ domain with Q²Π_Nη=0. Thus Π_NQη→Qη, while QΠ_NQη=0; closedness gives Qη∈D(Q), Q²η=0. This justifies treating ker Q modulo im Q (or its closure) as a Hilbert differential complex on its domain.

For an arbitrary Q-closed vector χ in this complex, not only the scalar state, there is the following exact range characterization:

χ∈im Q if and only if its harmonic projection P_{ker A_n}χ is zero and ∫_(aA_n>0)(aA_n)^−1 dμχ<∞.

The sufficiency is the cutoff construction in §2, which uses only these two conditions. For necessity, write χ=Qη for η∈D(Q). Then harmonic vectors are annihilated by Q*, hence harmonic projection of χ vanishes. On each bounded window B_N with aA_n bounded away from zero, the primitive from §2 is

   Q* (aA_n)^−1 Π_Nχ=(aA_n)^−1 Q*Q Π_Nη.

The operator (aA_n)^−1Q*Q on this window is the orthogonal projection onto the adjoint range: it is positive, selfadjoint and idempotent because Q²=0 and Q Q*+Q*Q=aA_n commute with the spectral operators; explicitly (Q*Q)²=(aA_n)Q*Q. Thus the primitive norm is bounded by ||η||, and monotone convergence yields the claimed integral finite. This also shows the constructed primitive is minimal norm in the orthogonal complement of ker Q. By contrast, membership in closure(im Q) requires only zero harmonic projection: the cutoff primitives show any such closed vector is a strong limit of exact vectors even when their norms diverge.

For illustration, a hypothetical scalar Q-closed state with a nonzero Lorentz-invariant massless one-particle pole and a generic smear nonvanishing near the exceptional direction n·p=−E at some E>0 has zero harmonic projection (individual ray carries no angular measure) but need not be exactly Q-exact. Its inverse-charge moment contains the angular integral ∫_{-1}^1 du/(k(1+u)) at fixed k>0 on the massless cone, and diverges logarithmically; the exact range criterion rules out a Hilbert primitive, while the reduced cohomology class is zero. This is an illustration of nonclosed Q range, not the asserted dynamics of pure SYM. The ordinary free two-gluino scalar bilinear itself has a two-particle continuum rather than such a massless pole; we are not claiming it is nontrivial as a free **Hilbert state class**. Its independently checked free *local polynomial* cohomology is a different complex. In the anomaly-selected physical scalar sector the spectral exclusion and inverse mass moment remove this range obstruction, yielding actual equality (2).

Independent same-family audit accepts exact range criterion, domains, spectral cutoff argument and inverse-charge moment. In the sector decomposition with unique invariant vector per cluster, the precise norm is ||P₀ barφ(h)Ω||²=|∫h|² ∫|b_λ|²dμ(λ), so a zero-integral h has no condensate projection even if condensates are nonzero. No local primitive or grade.
