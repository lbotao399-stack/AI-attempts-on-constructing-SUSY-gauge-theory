# Three odd matching sectors at every even side from 20 onward

[Physical theorems](UniformMatching.lean) · [Charged gap](MatchingGap.lean) · [Scalar spectrum](harper.md) · [Wilson trial](uniform_trial.md) · [Replay and inputs](RUN.md)

For every even $N\ge20$ on the equal-sided four-torus, every offset $\alpha\in\mathbb R^4$, and each of the three labels below, the signed Cartan field is in strict corrected gauge support. Its first charged half-overlap has complex nullity **one**, and the real adjoint representation on the complex spinors has nullity **two**. Their signed chiral differences are $-1$ and $-2$. Every positive singular value of the first charged half-overlap is at least $\sqrt{\pi}/(8N)$.

The source-free ordered Majorana Pfaffian on the witness starts with a strictly positive real coefficient of $m$. For any cohomologous representative and real gauge parameter $\beta$, the **integrated linear coefficient is strictly positive**. Vanishing of the integrated constant term remains equivalent to an unproved lower bound on the entire support.

These are direct Lean 4.32 results on the pinned YM graph. There is no input hypothesis about a clock basis, a scalar gap, a trial residual, a kernel count, a trace law or a numerical approximation to the sign. The proofs use neither a Python certificate nor an assumption about the remaining labels. In particular they also internalize the mathematical inputs previously checked separately for the side-20 matching witnesses.

## Statements to import

Import `MatchingGap` and open `Actual1655.EvenFlux`. The proofs use `Side` with `hn : 20 ≤ N.val` and `even : N.val = 2*n`. The enumeration `e : Order N` is the existing physical order parameter.

| Theorem | Conclusion |
|---|---|
| `matching_seed` in [PhysicalSeed](PhysicalSeed.lean) | Constructs the zero-offset trial, spin grading and complementary inequalities from the physical lattice. |
| `matching_counts` | Gives the charged and full nullities, charged index and full ordered trace for each real offset. |
| `matching_gap` | Gives $\|Dw\|^2\ge(\theta/128)\|w\|^2$ for all $w\perp\ker D$ on the first charged line, with $\theta=2\pi/N^2$. |
| `matching_integral` | From `Labelled b (pairedLabel m)` constructs the sign transport, positive-density field and pointwise coefficients. Gives reality and strict positivity of the integrated linear coefficient, and the exact criterion for a vanishing constant. |

## Signed physical lattice

The bit order is $01,02,03,12,13,23$. Use the Cartan supplier’s integer lift with zero unspecified upper entries and skew extension. The axis permutations are even, so reordering the shifts together with their paired gammas preserves the sum in the Wilson operator and the grading.

| `Matching` | Bits | Signed lift | Ordered axes | Spin line |
|---|---|---|---|---|
| `direct` | 100001 | $M_{01}=M_{23}=1$ | $0,1,2,3$ | $e_2$ |
| `crossing` | 010010 | $M_{02}=-1,M_{13}=1$ | $2,0,1,3$ | $e_2+i e_3$ |
| `outside` | 001100 | $M_{03}=M_{12}=1$ | $0,3,1,2$ | $e_2+e_3$ |

With $0\le x_i<N$, write the fundamental link as $\operatorname{diag}(e^{-is_i},e^{is_i})$, where
$$
 s_i(x)=\frac{\alpha_i}{2N}+\frac{\pi}{N^2}
 \left(\sum_{j<i} M_{ji}x_j-N[x_i=N-1]\sum_{j>i}M_{ij}x_j\right).
$$
The external sheet corrects simultaneous wraps. The corrected fundamental face half-angle is $\pi M_{ij}/N^2$, giving the strict $1/120$ fundamental chord and the represented $1/60$ cap from the preceding `magnetic_cap`. The signed forward translations have a negative seam at every wrap in **each** of the four directions. The first charge sees $e^{-2is_i}$, the opposite sees $e^{2is_i}$, and the neutral line has only the AP signs. The previous Pauli transport and chiral pairing give equal charged multiplicities. The neutral AP line has no kernel.

At zero offset each signed translation raised to $N$ is diagonal. A full turn gives a minus sign times the exponential of an integer multiple of $-2\pi i/N$. Thus raising to $N^2$ gives identity by evenness. [PeriodPower](PeriodPower.lean) proves this statement on `siteHop`, with no assumed power relation at nonzero offset. In the indicated order call the four scalar translations $U,V,S,T$. By [SiteWeyl](SiteWeyl.lean) they are unitary and
$$
 UV=qVU,\qquad ST=qTS,\qquad q=e^{-i\theta},\qquad
 [U,S]=[U,T]=[V,S]=[V,T]=0 .
$$

## Two-clock reduction and trial

Set $M=N^2$. [JointClock](JointClock.lean) first constructs a joint unit fixed vector $w$ of $U,S$. It projects the columns of an eigenbasis of $S$ with $\sum_{a=0}^{M-1} U^a$. This sum is nonzero because the first Weyl pair has a fixed vector. The image lies in the fixed space of $U$ and the sum commutes with $S$. A power of $T$ then moves the selected $S$ eigenvalue to one while preserving the $U$ condition.

[double_clock](DoubleClock.lean) constructs the columns $V^jT^k w$ for $0\le j,k<M$. Their joint eigenvalue pairs $(q^j,q^k)$ are distinct, so the columns are orthonormal. There are exactly $M^2=N^4$ columns. Both last-to-first shifts close by the power identities. [DoubleLap](DoubleLap.lean) proves that the scalar plane Laplacians become $L_p\otimes I$ and $I\otimes L_p$ with
$$
 (L_p f)_j=(2-\cos(j\theta))f_j-\tfrac12(f_{j-1}+f_{j+1}) .
$$
The [scalar bound](harper.md) and [Gaussian comparison](uniform_trial.md) give, for the normalized clock ground vector $g$,
$$
 0.49\theta\le\mu=\lambda_{\min}(L_p)\le\theta/2-\theta^2/64,\qquad
 L_p\ge1.46\theta I-0.97\theta gg^\dagger .
$$
The comparison uses a positive weight $e^{-(1-\cos x)/\theta}$ and a second weight obtained by multiplying by $\sin(x/2)$ on the punctured cycle. The latter excludes a second eigenvalue below $1.46\theta$. The Gaussian is a test for the upper bound only. [ClockUpper](ClockUpper.lean) applies that test to the actual cyclic matrix including the two endpoint edges.

In ordered axes put $J_{ij}=i\gamma_i\gamma_j$ and $p=(I+J_{01})/2+(I+J_{23})/2$. The spin vector in the table spans the common negative line of the two $J$ operators and has negative grading. Transport $g\otimes g$ to sites by the clock basis and tensor with that spin vector to get $v$. [ScaleInputs](ScaleInputs.lean) proves the two plane eigenvector equations and the following inequalities for any unit $w\perp v$, where $L$ is the full scalar Laplacian and expectations are at $w$,
$$
 \langle L\rangle\ge0.98\theta,\qquad
 \langle L\rangle\ge1.88\theta-0.90\theta\langle p\rangle .
$$

Use the original negative Wilson mass one, $A=L-I+\sum_i\gamma_i(T_i-T_i^\dagger)/2$, $H=\Gamma A$, $R=|H|$, $D=(I+\Gamma\,\mathrm{sign}(H))/2$ and $E=D^\dagger D$. Taking $c=1-2\mu\ge0.984$ eliminates the scalar part of $(A+cI)v$. The magnetic commutator and the two spin signs give
$$
 \frac{\|(A+cI)v\|^2+\|(A^\dagger+cI)v\|^2}{\|v\|^2}
 \le \frac{11}{8}\theta^2\le\frac32\theta^2 .
$$
This is proved by [KineticPair](KineticPair.lean), [KineticBound](KineticBound.lean) and [PlaneAssembly](PlaneAssembly.lean). The centering scalar $c$ is used only for this inequality. The sea mass remains zero for the kernel calculation.

## A common separating threshold

The charged phase obeys $0<\theta\le0.016$. [UniformForm](UniformForm.lean) and [MatchingSquare](MatchingSquare.lean) keep the spin correction in the magnetic square. With $C_i=\operatorname{Re}T_i$ and $d_i=(T_i-T_i^\dagger)/2$, set
$$
 B=\sum_{ij=01,23}\left(I+\operatorname{Re}\big[(C_i+\gamma_i d_i)J_{ij}(C_j-\gamma_j d_j)\big]\right).
$$
The bounds are $0\le B\le4I$, $B\ge p-2L$ and $H^2\ge(1-2.04\theta)I+\theta B$. For $0\le x\le4$,
$$
 (1-1.03\theta+0.49\theta x)^2\le1-2.04\theta+\theta x .
$$
Thus [AngleRoot](AngleRoot.lean) uses positive square-root order to give $R\ge(1-1.03\theta)I+0.49\theta(p-2L)$. No simultaneous diagonalization of $B,H$ is required. The previous exact polar identities yield
$$
 64 E\ge F:=4DRD^\dagger=R+\Gamma R\Gamma+A+A^\dagger\ge
 (2-1.96\theta)L+0.98\theta p-2.06\theta I,\qquad F\ge2E .
$$
Completing the squares in $R-cI$ and its grading conjugate bounds the two-sided trial operator below by $2cF\ge4cE$. Hence the trial energy divided by $\theta$ is at most $3/490$.

At general offsets the shift in direction $j$ acquires the phase $e^{-i\alpha_j/N}$. [AnglePhase](AnglePhase.lean) proves its distance to a power of $q$ in either orientation is at most $\theta/2$. Conjugating by powers of the other translation in each pair realizes the nearest powers independently and commutes with $p$. The chosen powers may jump. The continuity argument below uses the original field family. The resulting Laplacian satisfies
$$
 L_\alpha\ge0.9 L_{\rm moved}-4\cdot\tfrac92(\theta/2)^2 I
             \ge0.9 L_{\rm moved}-0.072\theta I
$$
by [AngleShift](AngleShift.lean). On the shifted hyperplane the lower bounds for $\langle L_\alpha\rangle/\theta$ are $0.81$ and $1.62-0.81\langle p\rangle$. They also hold at zero offset. Substitution in the bound for $F$ gives a minimum where the two branches meet, at $\langle p\rangle=1$. Thus
$$
 \frac{\langle E\rangle_{\rm trial}}{\theta}
 \le\frac{3}{490}<\frac{1}{128}<
 \frac{40203}{5000000}
 \le\frac{\langle E_\alpha\rangle_{w}}{\theta}
$$
for every unit vector $w$ in that hyperplane. The trial on the left is always at zero offset. Only the right side requires uniformity in $\alpha$.

The resulting low eigenspace at zero offset is one-dimensional. Both $D$ and $\Gamma$ preserve it. On the line $\Gamma D\Gamma=D^\dagger$ implies self-adjointness of $D$, and the half-overlap GW circle forces the low eigenvalue to be exactly zero. A positive-grade null vector is excluded because it lies in the complementary hyperplane. The signed index stays constant on the continuous safe Cartan family for each label. Together with the upper bound one at every offset, this gives a single negative-grade zero everywhere. The opposite charged line and the AP neutral result now give the full adjoint counts.

Finally, the hyperplane bound transfers to the true kernel complement. Given $w\perp\ker D$, subtract a multiple of a nonzero kernel vector to put $w$ in the hyperplane. The required denominator is nonzero by the same gap. The image under $D$ is unchanged and the norm can only increase. Thus `matching_gap` gives
$$
 \|Dw\|^2\ge \frac{\pi}{64N^2}\|w\|^2 .
$$
The bound shrinks with side length. It covers this first charged line on this witness family.

## Integrated statement and scope

For the single oriented adjoint Majorana Pfaffian the two zero modes contribute one power of $m$. No division by the vacuum or extra determinant is used. The prior `linear_iff_two` applies because the undivided source-free linear coefficient is continuous and real nonnegative on the entire support. Its strict positivity at a supported field implies a positive integral against the corrected density and probability Haar. The field can be transported to any `Labelled` representative by a link-sign change, with the previous spectator pullback. The criterion for the integrated linear coefficient to **lead** is still
$$
 Z(0)=0\quad\Longleftrightarrow\quad
 \forall U\in\operatorname{tsupport}(\text{gauge density}),\ \dim\ker D_{\rm adj}(U)\ge2.
$$

No sector-wide floor or trace residue is derived. The other 25 odd labels remain open in this lane, as do general gauge-field gap estimates, nonvacuum source signs, comparison of normalized sectors, and continuum or thermodynamic-limit claims. There is no identification of inequivalent twisted partitions, no new sea mass, no use of a fine-field fundamental smoothness theorem on a corrected odd field, and no extrapolation from the finite regression checks.
