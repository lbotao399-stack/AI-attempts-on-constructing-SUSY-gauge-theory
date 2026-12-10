# R122: the repeated-square high band on coherent columns of the original Wilson cut

**Claim and normalization.** For the raw four-link multiplier $R_d=\operatorname{Ad}(P^d)$, with one common wavefunction input for its nine matrix entries, a band of width $O(\sqrt{\beta\log\beta})$ around spin $d=\lfloor r\beta\rfloor$ on **all four links simultaneously** carries squared Frobenius-summed norm
$$
 \sum_{i,j=1}^3\big\|B\,M_{(R_d)_{ij}}\big\|_{X,2}^{\,2}
   =2+O_r\!\left((\log\beta/\beta)^{3/2}\right).
$$
The full squared norm is exactly $3$. This uses the **original normalized positive cut density on the physical input columns**, not Haar in place of that density. The output is a direct sum of possibly charged open matrix entries; this is **not** a result for the color-contracted physical source $V$, the full signed correlation, a $J$-dressed mark, or the integrated rotation defect. The upper and lower bounds below hold already for arbitrary coherent input columns of bounded spin, not only their diagonal average.

**Pins.** Human Renko6626; native GPT-6.2 Astra (no Codex); original Wilson–Majorana all-AP ordinary cut on the strict inner negative subpole, $\beta=4\log N$, center per selected mass if needed. Issue #300 / PR #303, input f644b98f03e5349847554c022d3209b81f62e035; frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2. Inputs: square_spin_review122.md (8696a738a2e3fc6fe0b2f18d3067579a562d4219) for the harmonic calculation on the actual repeated square; hessian_candidate116 §3 (08adb4dee4839c4e14df91edc954df05e4445e87), tilt_bound_review121 §§1–2 (afcc9e443f6536124bc09382dcf565f04fa32bfa) for the genuine original one-cut spin moment. Prior R121 had already proved a coherent high-box lower for the **character trace**. Here the field retains all nine raw matrix entries in a sum of squared norms, and there is a two-sided concentration statement with a shrinking relative width. Use any fixed $r>0$ (for an R118-retained single closed square sufficient is $(4\cdot.27+3.9)r<.60$); the path still has its coefficient $s^{4d}$ in the physical expansion. Nothing here takes $r\to0$ uniformly.

## 1. Exactly high spin, before using the physical law

For $P=(\cos\theta,n\sin\theta)$ let $N(n)=nn^\mathsf{T}$ and write
$$
 E_d=R_d-N=(I-N)\cos(2d\theta)+B(n)\sin(2d\theta).
$$
Here $B(n)$ is the cross-product matrix with the sign matching the adjoint action. Choose $n$ arbitrarily at the two central elements, a Haar-null set, without changing the multiplier on the gauge Hilbert space. Both $N$ and $E_d$ are bounded; neither is claimed to be a finite coefficient polynomial. Pointwise in $P$ the Frobenius inner product $\langle N,E_d\rangle_F=0$, $\|N\|_F^2=1$ and $\|E_d\|_F^2=2$. For every $d\ge2$, the complete coefficient support of **each entry of $E_d$** lies at spin $j\ge d-1$. Indeed:

* The scalar part of $\cos(2d\theta)$ is the difference of the two adjacent characters divided by two. The skew part is proportional to $\sin\theta(C_{2d-1}^{(2)}-C_{2d-3}^{(2)})$ as in the reviewed square calculation.
* The traceless part of $N$ has angular degree two. Against a spin $j$ harmonic at this angular degree the radial oscillatory integral is proportional to $\int_0^\pi \cos(2d\theta)\sin^4\theta\, C_{2j-2}^{(3)}(\cos\theta)\,d\theta$ for integer $j\ge1$. Its nonoscillatory factor has maximum Fourier degree $2j+2$; the integral is zero for $j\le d-2$. All other angular components are orthogonal. There are no half-integer-spin components, since $N$ and $E_d$ are even under $P\mapsto-P$. By the four-link composition argument this lower support holds in each of the four links.

Thus $N$ and $R_d$ have identical coefficients through spin $d-2$. In particular the spin-zero Frobenius weight of $N$ is $1/3$; its spin-$j$ squared weight, for **every** integer $j\ge1$ (choose $d\ge j+2$), is $24/[(2j-1)(2j)(2j+2)(2j+3)]$. Subtracting the finite low sum from $\|N\|_{F,\mathrm{Haar}}^2=1$ gives the rigorous one-link tail, with all spectators fixed:
$$
 \|N_{\ge J}\|_{F,\mathrm{Haar}}^2
 =\frac{2}{J(2J-1)(2J+1)},\qquad J=1,2,\ldots.
$$
One may use partial PW sums only for this identity in $L^2$; no uniform convergence of the angular projector near a central element is assumed.

## 2. Finite coherent estimate

Let $q$ be a nonnegative integer with $J=d-1-2q\ge1$. Write $L$ for the simultaneous input projection $j_e\le q$ on the four links, $H$ for the simultaneous lower-only output projection $j'_e\ge d-1-q$, and $B$ for the simultaneous **finite** box $d-1-q\le j'_e\le d+q$. These commute with the local endpoint gauge actions; none need commute with $X$. Every matrix entry is a multiplier on the full gauge/Fock space, with the abstract projections applied to the output copy of that space. For every $\psi=L\psi$, the high-support result implies $H E_d\psi=E_d\psi$ entrywise. A direct justification avoiding infinite products of expansions: in one link, test against a mode of output spin $j'<d-1-q$. With spectators fixed, its conjugate times the input is a finite PW function supported at spins $\le j'+q<d-1$. Every coefficient of $E_d$ against this vanishes. This fibre calculation is valid for unbounded spectator norms by Fubini and boundedness of $E_d$; fixed-energy subspaces on that one link are finite dimensional, with arbitrary Hilbert-valued spectator coefficients. Repeating for the four commuting lower projectors proves the claim. In contrast $B E_d\psi=E_d\psi$ need **not** hold: $E_d$ can have arbitrarily high spin.

The polynomial $R_d$ has bandwidth $d$ per link, so $H R_d\psi=B R_d\psi$ on these low inputs. Using $H=H^*$ in the vector-of-entries Hilbert space and the exact pointwise orthogonality,
$$
 \|B R_d\psi\|_F^2=\|E_d\psi+H N\psi\|_F^2
 =2\|\psi\|^2+\|H N\psi\|_F^2 .
$$
For the last term it suffices to keep just **one** output lower projection, on a chosen constituent link. The one-link truncation $N_{<J}$ has maximal spin $J-1$ and its product with $\psi$ cannot reach $d-1-q$. For fixed spectators, the PW evaluation bound on this single input link is
$$
 \sup_{U_e}\|\psi(U_e)\|^2
 \le K(q)\int\|\psi(U_e)\|^2dU_e,\qquad
 K(q)=\sum_{h=0}^{2q}(h+1)^2
     =\frac{(2q+1)(2q+2)(4q+3)}6.
$$
It follows by Cauchy–Schwarz on the orthonormal coefficient basis $\sqrt{2j+1}\,D^j_{mn}$; unitarity makes the sum of evaluation norms squared exactly $K(q)$. Half-integer spins of the input are included. The map from that one link to $P$ is a translation, or translation after inversion, with the spectators fixed; hence the conditional Haar norm of $N_{\ge J}$ is the same number for every choice of spectators. Use it to bound $\|N_{\ge J}\psi\|_F^2$ and then integrate the spectator norm, obtaining
$$
 2\|\psi\|^2 \ \le\ \|B R_d\psi\|_F^2
 \ \le\ \left(2+\frac{2K(q)}{J(2J-1)(2J+1)}\right)\|\psi\|^2 .
$$
Crucially this is one power of the three-dimensional group evaluation cost, not its fourth power. The use of Haar in this deterministic Hilbert-space inequality is not a physical independence assumption.

## 3. Transfer the column estimate to the actual thermal input

Let $\rho_X$ be the normalized positive physical cut density of R121, $\|A\|_{X,2}=\|A\rho_X^{1/2}\|_{\mathrm{HS}}$. The underlying signed Wilson TV only enters in the already established one-cut character bound. Its one-link corollary, for $t\ge0$, is $\nu_X(e^{tj_e})\le8(1+\mathrm{sp})e^{\beta(\cosh t-1)}$, by the positive fraction of magnetic substates at least $j/2$ in $M_j(2t)$. Set $q=\lceil 4\sqrt{\beta\log\beta}\rceil$. With $t=q/(2\beta)\to0$, the four marginal union bound and $\cosh t-1\le t^2$ eventually give
$$
 p=\operatorname{Tr}\rho_X(1-L)\le32(1+\mathrm{sp}) e^{-q^2/(4\beta)}
 =O(\beta^{-4}).
$$
The bound uses four marginal probabilities in the **same** state, not their product. Apply §2 to each column of $L\rho_X^{1/2}$ and sum to obtain its dimension-free bounds times $1-p$. The full vector-valued multiplier has exact norm $\sqrt3$, since it maps a common input to nine entries whose pointwise squared sum is $3$. Consequently, writing $A=B M_{R_d}$ with all nine outputs, the difference between $\|A\rho_X^{1/2}\|_{\mathrm{HS}}$ and $\|A L\rho_X^{1/2}\|_{\mathrm{HS}}$ is at most $\sqrt{3p}$. Both norms are at most $\sqrt3$, so their squares differ by at most $6\sqrt p$. This step retains possible interference between the two input projections; it is not a spin-dephased trace. Since $J\sim r\beta$, the finite-box upper correction is $O_r((\log\beta/\beta)^{3/2})$, which dominates the smaller $O(\beta^{-2})$ interference bound. This proves the claimed result, for the specified unintegrated, uncontracted raw diagnostic only.

**Exclusions and checks.** No lower bound is asserted for any specified single matrix entry, externally contracted color polarization, physical chronological mixed word, or hopping-weighted sum; a vector parallel to $n$ is fixed pointwise by $R_d$. Uniformity of the unweighted Frobenius norm is not what D06 demands. No new obstruction or credit. Native exact verify_coherent_square122.py uses monomial polynomials and orthogonal triangular decomposition on actual SU(2), 120 coherent character-superposed inputs including half-integer labels, all three color tensors and full band projections; these states are not a numerical thermal ensemble. CoherentSquare122.lean contains seven finite projection, Gram, count and scalar-bound checks under strict Lean 4.36. The thermal use of the signed normalization, harmonic support and physical interpretation are analytic, not Lean-mechanized.
