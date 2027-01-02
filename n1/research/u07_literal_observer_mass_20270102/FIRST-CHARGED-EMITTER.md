# First actual raw charged entry of the selected transfer

U07 / original adjoint overlap, issue 305. A source-specific
specialization of the actual [first stationary graph/scalar and
marked emitter](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2b87bdf54aa2e2c38a78a275617c089da774009c/n1/research/overlap_adjoint_20261205/overlap_native_first_stationary_generated_marks_jan02.md)
at exact branch input 2b87bdf54aa2e2c38a78a275617c089da774009c,
not an all-depth fitted charged column or score increase.

## 1. Exact original mass phase and raw slot order

The source of [Words (1)–(4)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
uses ordered Weyl pair (1,2), J_spin,12=1, J_spin,21=−1; the
original charge matrix is C=−J_spin Γ. Denote the coordinate
vector at site x, chirality σ, spin partner p and color a by
e_(x,σ,p,a). The literal centered X slots are

    X_{+,1,a} = a†( e_{+,2,a}),
    X_{+,2,a} = a†(−e_{+,1,a}),
    X_{−,1,a} = a( e_{−,1,a}),
    X_{−,2,a} = a( e_{−,2,a}).

Sites have been suppressed on the right. Removal is antilinear in
its argument, but every displayed coefficient/sign is real. The
actual [Charged Action (1)–(3)](../overlap_adjoint_20261205/overlap_charged_action_dec25.md)
has bare z=m/a and exponential perturbation linear in z with
generator a Σ_{x,σ} Z_σ(x), where

    Z_+(x) = Σ_a X_{+,1,a}(x)X_{+,2,a}(x),
    Z_−(x) = −Σ_a X_{−,1,a}(x)X_{−,2,a}(x).

In particular −X^T C P_σ X/2 equals Z_σ, with the minus sign
on the witness convention M_σ=X^T C P_σ X/2. The physical
mass direction is the common signed pair sum; an overall choice
of sign on its two coordinates does not change its eigenvalue.
The above is the **unscaled centered** polynomial. No factor i²,
no uncentered CAR contact, and no auxiliary source dilation is
to be inserted into this actual bare mass factor; they belong
to the reconstruction of physical uncentered field words in
Words (3) or Charged Action (3), not this insertion.

The original Σ_a color singlet is invariant under the actual
relative Γ rotation exactly on the same ordered slots: see
[ChargedPair.lean](ChargedPair.lean) and source pins in the
charged running crosswalk. This holds on the repaired branches
too, not only the unseeded weak germ. Thus when the corrected
comparison is Qorig Γ(r^-1), the literal raw same-site insertion
commutes past this color rotation, without recomputing its
coefficients or introducing a new contact. This is source
invariance, not an upper bound on the full corrected generator.

## 2. The exact first same-type emitter on the occupied compression

Use the original [Rectangular (2),(5)–(7)](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md)
and the exact first stationary G_N=I_N=0 source from the above
branch. At the actual first step the top incoming dressing is
one. On its admitted invertible rectangular compression the
full target Gram is

    Z = F P F† + Q (1−H) Q†,
    W = Z^-1,  K = P F† W,  T = (1−H) Q† W,
    M = K F,  E_h = K Q H,  E_p† = T F.

Use the actual phase-fixed paired wedges, with λ=det A and the
literal output state λ wedge(1+Y) Ψ_H, Y=−T Q H.
Here M is the oblique contraction matrix, not the physical Dirac
inverse and not the dimension-three P3 reading matrix. The
corrected source uses the actual P1 old incoming row and the
aligned P0 compression plus Γ, not an assertion these are equal
on every raw field. All quantities above on the corrected
component use the same full target inverse as its unmarked
output. At singular compression keep the original determinant
(2): do not use W there or set the higher source coefficients
zero merely because λ vanishes.

For the isolated same-chirality raw bilinear on this ket the
ordered transfer gives

    Z_+^out(x)
      = Σ_a a_c†( E_p† e_{+,2,a})
              a_c†(−E_p† e_{+,1,a}),
    Z_−^out(x)
      = −Σ_a a_c( E_h† e_{−,1,a})
               a_c( E_h† e_{−,2,a}).

These are exactly the original two slots in their original
order. There is **no internal contraction** of these two same-type
letters in either pair: Rectangular (7) has zero same-type
contraction, irrespective of the value or obliqueness of M.
In the plus term the first row is the rotated second spin
coordinate and the second row bears its literal negative sign.
If one rewrites that term in coordinate order 1 then 2, the
fermionic interchange cancels that sign; it is not an
independently supplied positive pair amplitude. The minus sign
remains on the ordered removal pair.

On the invertible component the unexpanded raw transfer is λ
times Z_σ^out(x) acting on wedge(1+Y) Ψ_H. Since E_p† has range
in ker H and E_h† has range in ran H, those two surviving output
slots are the genuine particle/hole excitation types relative to
H. They anticommute individually with the other excitation
letters, and a complete pair commutes with the even graph
exterior exponential. Thus the paired output is genuinely its
degree-two exterior multiplication; it is not a different
coarse normal ordering with hidden lower terms.

If two marked pairs occur simultaneously (including coincident
sites), the identical complete ordered four-letter transfer
must instead be used. No internal contraction *within each*
same-type pair implies neither that there are no cross
contractions *between opposing chirality pairs* nor that their
product can be squared as a scalar. Repeated same signed slots
are zero by the original exterior order, not an extra factorial.
Likewise when applying this raw source to the corrected startup
regular/forced representation, every cross contraction with the
old actual startup E_N/K_N lists must be kept in the full ordered
coefficient; the isolated open-pair formula is not a license to
discard them. The original marker belongs to the actual source
list, not an independent new noise or held gauge draw.

## 3. Actual first local marked coefficient and its price

At the bare-to-first step a source z differentiates the literal
physical unscaled ket with the factor a Σ_{x,σ} Z_σ(x) applied
on the left. Use the exact same gauge/startup weight and normalized
finer history kernels as the unmarked first step. The isolated
admitted invertible occupied contribution is consequently the
integral of a Σ_{x,σ} λ Z_σ^out(x) wedge(1+Y) Ψ_H with
those actual weights. The full actual coefficient is its exact
complete ordered source extension with all genuine startup
companion lists and singular determinant strata, not just this
isolated term.

On the actual weak output chart let F_k denote the [z^k]
coefficient of the full integrated ket in the coarse excitation
exterior algebra of [Charged Action (4)](../overlap_adjoint_20261205/overlap_charged_action_dec25.md).
Let s_k be its scalar component. The true s_0 is nonzero on
that chart; on this actual charge-invariant weak branch, charge
conservation makes s_1=0 for the local same-charge mass insertion,
also after the corrected charge-preserving slots and seeds. We
make no assertion of this scalar vanishing for an arbitrary
noninvariant reference chart. For its even exterior
logarithm the exact derivative is F_0^-1 F_1 − s_1/s_0.
Since F_1 has zero scalar, multiplication by the positive-degree
part of F_0^-1 does not affect its exterior degree-two projection.
This remains valid if F_0 has nonconstant neutral exterior
coefficients; its scalar inverse is the true full integrated s_0,
not a quotient of separately integrated fitted terms.
Therefore its first normalized degree-two source read is
P3([F_1]_degree2)/s_0, in the literal prescribed signed
placement. All auxiliary wave/contact restoration belongs to
that same unmarked scalar normalization. This describes the
actual normalized first coefficient as an integral of the
complete original polynomial, rather than as a separately
measured bilinear form on the output links. It does not compute
a numerical value of that integral.

The genuine fixed-index admitted first-step curvature/end source
in the construction branch provides the mixed open end
s_L ≤ K_P C L^-3/2, where K_P accounts for the independently
repaired incoming P1 projection cost, and the actual primitive
weights h for each slot are kept. The specified bare mass site
has initial canonical two-slot norm ≤C_colour h² (including
the fixed three-color sum). The isolated two-open end
contribution accordingly costs at most

    C_colour h² (K_P C)^2 L^-3

in the output two-slot norm on that admitted support. A mass
coefficient a per specified site multiplies this price once.
The original P3 reading has the inverse two-slot weight h^-2,
so the normalized *isolated* site coefficient is bounded by
C_colour (K_P C)^2 a L^-3 with the genuine pre-L end constant
of the admitted fixed-index source. Summing the true L⁴ children
of a root for the constant physical mass direction gives
C_colour (K_P C)^2 a L. This is exactly the dimension-three
canonical power, not a fitted sharp eigenvalue multiplier.
The actual first-step complete regular/forced integrated
source and its marked extension have the original pg and
seed exp(−c S²) estimates conditional on their admitted
physical gauge and selected covariance inputs; these estimates
do not prove the sharp normalized λ or the all-depth product.
The first cumulant/short wave zeros and corrected actual
chronological returned norms still have to be supplied.
There is one additional source-level first-step consequence of that
construction branch. Its [corrected occupied primitive hit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2b87bdf54aa2e2c38a78a275617c089da774009c/n1/research/overlap_adjoint_20261205/overlap_native_corrected_occupied_primitive_hit_jan02.md)
is multilinear in actual marked coefficients. It pays the
corrected comparison/changed-path terms only on genuine seeded
components, with the specified-root bound on the completed
actual list, retaining the common mask restores. At the top
the incoming data are the original Startup(2) E_N,K_N and
G_N=I_N=0, with one actual first stationary output G/I just
constructed. Inserting the above genuine raw pair into this
bounded first-step source therefore supplies the corrected-only
seeded difference cost C_L P_N a exp(−c' S_N²) per specified
output parent (all true local children summed, h weights and
actual reading included), under that branch's original admitted
gauge/selected covariance inputs. The physical normalization by
a L after the single P3 read gives an absolute bound
P_N exp(−c' S_N²) on the corrected-only dimensionless first
charged coefficient, with fixed L factors absorbed in P_N.
This prices the literal extra comparison source on the first
same-input step, not the difference between two separately
fitted old/new λ values. If one isolates a same-input principal
coefficient bounded away from zero by the original normalized
inverse criterion, the corresponding relative error has the
same price. The **actual first sharp** low reading and return
fit still cannot be deduced from this seed estimate alone.
It also says nothing about deeper generated stationary/source
inputs satisfying the same local hypotheses. No grade is advanced.
