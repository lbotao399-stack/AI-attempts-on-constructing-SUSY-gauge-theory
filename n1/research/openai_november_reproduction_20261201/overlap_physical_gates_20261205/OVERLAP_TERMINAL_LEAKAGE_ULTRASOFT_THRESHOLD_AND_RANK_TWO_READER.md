# Only ultrasoft terminal misses can obstruct the true transport susceptibility

Original massless adjoint overlap, native Q, P=Q*Q, A=D+τP, τ≈a=N^-1, V=N⁴, and beta=4 log N. Uses previous terminal leakage note. No fixed-reference substitution and no score gate.

## Sharp high part of the terminal leakage

Set G_D=I+iK_f, K=QK_fQ*, M=(1+τ)²I+τ²K². On the true regular sector the only uncontrolled term in the averaged terminal susceptibility was
 L_miss=τ(1+τ)|| (I−P) K_f Q* M^-1/2||_HS².
For any 0<ℓ≤1 let Π_ℓ be the genuine fine |D| spectral projector for singular values below ℓ. Because |D| and K_f commute, ||K_f(1−Π_ℓ)||≤1/ℓ. With r fixed and M≥I, the high piece has HS norm²≤r/ℓ², with no gauge or source smoothing. Thus
 L_miss/V ≤ C a^5/ℓ² + (C τ/V)|| (I−P) K_f Π_ℓ Q* M^-1/2||_HS².
The first term is negligible for ℓ≫a^(5/2) and O(1) at ℓ≈a^(5/2). This eliminates all spectral scales from the ordinary physical window O(a) far down to the almost ultrasoft band, uniformly pointwise on genuine fields. Low and high outputs of I−P need not be orthogonal; the factor two triangle-square is used. Crucially the low term keeps M from the entire exact detector: do not use its low-only replacement without an actual error bound, since cross-polarized detector channels can cancel. Therefore an ambient proof needs only the actual ultrasoft missed-frame moment O(V/τ) after weighting by T, rather than controlling the entire inverse in the strongest existing external Green criterion.

A refined measure uses the actual attached vector Q* M^-1/2. Let dµ_T(λ)=E_top Tr[M^-1/2 Q dE_|D|(λ) Q* M^-1/2], an exact finite positive measure in the same history. Then the soft term is bounded by C τ/V ∫_(0,ℓ) λ^-2 dµ_T(λ), and can instead be tested with the smaller true projected leakage above. For example a sufficient quantitative alternative is µ_T((0,t])≤C(V/τ) (t/ℓ)^ε t² for every 0<t≤ℓ at fixed ε>0, proved by the elementary Stieltjes layer-cake. This has no independent mode or sign assumption. If T has a singular-sector measure component, one must use the next polynomial cofactor readout rather than silently ignoring that component. In the ordinary analytic sector connected to nonzero regular fields the zero set is Haar null.

## Exact rank-two positive leakage readout through zeros

The previous Woodbury trace split admits a stronger block form:
 (I−P) Re A^-1(I−P) = (I−P)+Y Y*,
 Y=√[τ(1+τ)](I−P)K_f Q* M^-1/2.
Proof: In the exact inverse G_A=G_D−τ G_DQ*[(1+τ)+iτK]^-1QG_D, both off-terminal legs of G_D are i times their K_f blocks; hence the correction to Re is positive and equals YY*. In particular the whole miss residue is a positive operator on the **original** missed fine directions, with rank at most r and no cancellation against the UV volume term. It commutes with Γ and the Majorana quaternionic involution: Y anticommutes with Γ between fine and terminal spaces and intertwines the Majorana action up to the harmless sign. Thus one can choose a physical covariant quaternionic rank-two projection F in P^⊥ that attains the largest eigenvalue λ≥L_miss/r, by choosing a maximizing Kramers pair in one chiral sector. Degeneracies permit a Borel measurable projection, and selecting λ via max rather than a basis ensures the result is gauge-invariant. An arbitrary fixed or literal observed F is also valid with its actual expectation instead of λ.

For every such genuinely chiral, J-invariant rank-two F in P^⊥, F G_A F is scalar nonnegative on its range: Γ has fixed chirality there, so the compression is Hermitian by Γ-hermiticity; commuting with a quaternionic antiunitary on a single pair then forces it to be a real scalar. In the maximizing case the scalar is exactly 1+λ. Hence the genuine positive top diagnostic with σF has the exact affine contact identity
 T_F(σ) = T [1+σ(1+λ)].
No higher coefficients or inverse factors survive this rank-two Pf update. The same equality with λ=(1/2)Tr(FYY*) holds for any such F. Defining T_F by its cofactor polynomial, the *increment itself* is defined through exact zero sets; the maximizing formula holds on regular fields and through continuous regular selections where available. For a rank-two positive fixed F added to A, the Pf is affine in σ by its rank-two skew update, independent of any inverse. Consequently on the regular actual top law,
 E_top L_miss ≤ r [ (∫W T_F(σ))/(σ Z_top) −σ^-1−1 ].
 and conversely the readout ≤E_top L_miss/2 after subtracting baseline and dividing by σ since the maximizing nonzero eigenvalue is itself doubled. Choose σ≈τ without changing the original physical numerator/top law. The previously missing O(V) susceptibility is **equivalent up to fixed r** to the true increment ratio ∫W (T_F−(1+σ)T)/Z_top=O(σ V), just one native positive diagnostic first moment. There is no spectral-sign cancellation in this bound and no demand for a small sup detector residual. It still requires a genuine ambient integrated augmentation upper; rank-two algebra alone does not supply it.

This provides an exact test separating the accepted controlled UV baseline from the obstructive, very low physical overlap poles, with a through-zero cofactor implementation on the same original native histories. It does not assert valid ambient occupation of a special coherent sector, nor a lower for the signed propagated mixed source.
## Exact occupied index sectors: no bare invertibility required

For every field where actual A is invertible, D need not be invertible. Put G_A=A^-1. The overlap identity Re D=D*D gives directly
 Re G_A=G_A*(D*D+τP)G_A=I−τ(PG_A+G_A*P)+τ(1+τ)G_A*P G_A.
Hence the exact positive missed operator is now defined as τ(1+τ)(1−P)G_A*P G_A(1−P), and L_alt=τ(1+τ)||Q G_A(1−P)||_HS². This equals L_miss on regular D by the preceding Woodbury formula. The remaining trace on P lies between 0 and r/τ in every sector: B=Q G_A Q* satisfies Re B≥τ B*B by Re A≥τP, so ||B||≤τ^-1. Therefore Tr Re G_A=(dim fine−r)+Tr_P Re G_A+L_alt universally on true nonzero top, not presuming a trivial-index sector or continuity from a sector with regular bare D. The rank-two maximizing contact applies verbatim using this positive missed operator. Only A=0 issues, not bare D=0, require the polynomial nonzero-top complement.

For any actual occupied exact index sector with exact bare kernel Π, require a verified capture QΠ with smallest nonzero singular ≥c0 and rank equal to dim Π, and fine high |D_h|≥g. The exact row equation QG_A=B0+B1, resolved into terminal T0=ran(QΠ) and its orthogonal complement T1, gives
 B0=τ^-1 [(QΠ)*|_T0]^-1 Π,
 B1=(I+τ P1 Q_h D_h^-1 Q_h* P1)^-1 P1 Q_h D_h^-1[(1−Π)−τ Q_h* B0].
Indeed apply Π and 1−Π to A G_A=I and use each terminal projection; accretivity of D_h^-1 ensures the displayed terminal inverse norm ≤1. Thus ||QG_A||≤(τ c0)^-1+g^-1(1+c0^-1), and L_alt≲_r τ[(τ c0)^-2+g^-2(1+c0^-1)²]. In particular an entire exact topological sector with uniform capture c0 and nonzero fine gap g≳a^(5/2) is harmless for the O(V) susceptibility, despite D identically singular on its open gauge sector. This is a genuine deterministic comparison applied to an actual set, not an ambient probability assertion: the missing occupation/control is exactly the noncaptured or much softer complement. It also clarifies why silently discarding the bare D-zero set even in admissible fields would be incorrect.
