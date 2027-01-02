# Exact seam and ordered raw source pullback

The literal finite-volume target in `Paper/Target.lean` uses the seam
(x_i=N/2); `YM/CF/Brace/Quartz.lean:northZ` uses `Lat.anticut`,
the seam (x_i=-1). For (N>1), write (s_N(x)=1) for
(x\le\lfloor N/2\rfloor), (s_N(x)=-1) otherwise, for the canonical
integer representative (0\le x<N). On the circle,
[
 \epsilon_{N/2}(x)=s_N(x)\epsilon_{N-1}(x)s_N((x+1)\bmod N).
]
This includes the wrap edge and the coincident seam at N=2. The
one-dimensional identity is proved in `SeamChange.lean` (see log for
the exact replay status). Product over four axes gives (z(x)=\prod_i
s_N(x_i)); along an axis edge all other factors appear twice and
cancel. Define the diagonal real unitary (Z_{x\alpha a}=z(x)). Since
(z^2=1), both forward and backward Wilson shifts obey
(T_{\mathrm{opposite}}=ZT_{\mathrm{last}}Z). (Z) commutes with every
spin matrix, including the grading and charge conjugation, and hence
(H_{\mathrm{opposite}}=ZH_{\mathrm{last}}Z) by the exact original
WilsonFrame formula. Approximation polynomials of H commute with this
transport; the convergent native projector approximation on the
admissible finite Wilson band then gives the exact same relation for
the sign projector and for D. No physical overlap inverse appears.

The color transport is also exact. Let B be
`Paper.Index.basis'` (one trivial slot times its explicit 3x3 adjoint
basis). The native symmetric color pairing S satisfies
(B^\dagger S\bar B=-1). Choose (B_+=iB). It retains both
isometry/coisometry and the gauge-representation intertwining law,
but (B_+^\dagger S\bar B_+=1). Thus the global site/spin lift of
(B_+) takes the native spinJ times color-pairing donor exactly to
the literal (J=\mathrm{spinJ}\otimes1_3). In particular the common
choice (B_+) avoids a rank-dependent donor phase even before one
uses an index multiple-of-four theorem. Compose with Z for the
seam-corrected identity. Z preserves J because each site sign occurs
twice. Exterior power transport of the occupied donor
(`Fock.filled_twist` and the exact relabeling of complete slots)
maps both the fixed positive-chirality and field-dependent occupied
ket simultaneously. This is the basis convention of original
`overlap_occupied_words_dec24.md` equation (3), all ordered raw
words, not the finite heat asymptotic formula. On the compact
nonzero cutoff support the complete raw Gaussian coefficient is
therefore compared without discarding zero modes.

The source map is not the identity in seam coordinates:
(\lambda_{\mathrm{opposite},p}=z(x_p)\lambda_{\mathrm{last},p}).
Every ordered raw monomial's coefficient transforms with the product
of its site signs. The exterior measure determinant is
[
 \det Z=\prod_{x}z(x)^{4\cdot3}=1,
]
regardless of which full component ordering is chosen. A literal
bilinear contains two same-site factors and the independent
constant (-6\cdot1), all invariant. A literal strength field
(Σ_a F_{\rho\sigma}^a(x)\lambda_{\alpha a}(x)) acquires
exactly (z(x)); its plaquette coefficient is unchanged by the
fermion seam, and color-basis transport is performed in the same
original gauge field. Products preserve the ordered list (no
permutation of odd insertions). For sites in a fixed bounded
physical support, the target's centered representative
(x_i=\operatorname{valMinAbs}(x_i)\) is eventually strictly
between the antipodal boundaries. Here z(x) equals the sign of
the native antiperiodic lift when the centered coordinate is
negative: each negative coordinate wraps once, so
(z(x)=(-1)^{\#\{i:x_i<0\}}). It is not identically +1 on a
neighborhood of the physical origin. Raw odd separated insertions
must retain these signs; they cannot be omitted on account of
even total fermion parity.

The literal `Paper.berezin` uses `Fintype.equivFin` rather than
a hand-chosen paired order. The seam determinant is exactly +1;
the remaining paired-vs-literal Pfaffian orientation can be a
single constant sign, independent of U and β because the full
component order is fixed at each N. The original all-word identity
is formulated with the paired order, in which Pf C=1. A different
order multiplies every integral by the *same* permutation sign,
including vacuum and all raw marks; only the normalized ratio
cancels it. This sign is not silently declared +1 for the absolute
target integral.

This is a finite-volume algebraic bridge candidate. The scalar
factor and Haar bridge are in `PaperBareBridge.lean`; branch
startup and actual exact source phase are in the native candidate
files. Native compile, the full source receiver, and selection
through the actual corrected family remain outstanding.

## Literal charge-conjugation sign

There is a second exact convention discrepancy. In the original
all-word theorem, C_old = -J Γ and the formula has i^k on a
degree-k raw word. In literal Paper.Symmetry, chargeConj = +J Γ
by its explicit matrix and the explicit grading. These are
negatives, whereas D = P_+ Π + P_- (1-Π) agrees. For a homogeneous
raw word of degree k in d=12 N^4 generators, only the degree
d-k term of the Gaussian contributes; reversing its quadratic
form multiplies it by (-1)^((d-k)/2) for even k. Since d/2 is even,
this equals i^k. Odd k integrals vanish, as do words with repeated
Grassmann generators. Consequently the literal charge convention
has exactly i^k times the old coefficient, hence the raw
Fock coefficient *without* the extra i^k for even k (i^(2k)=1).
The fixed color basis iB picks native +J donor and keeps the
same Fock column a + J a†. The literal local bilinear's own
coefficient is +J Γ P_±, not the old −J Γ P_±. Its additive
-6 contact is unchanged. The absolute Pf orientation sign is
common to all degrees as described above.

This sign changes marked expectations relative to incorrectly
reusing the old formula, but not the vacuum. It must be applied
before any summation of mixed observables.

## Independent exact replay

The verify_literal_raw_charge.py replay uses the original independent frame
generator (sibling overlap_adjoint_20261205), but calculates the
literal Gaussian coefficients by a separate recursive complement
Pfaffian and the actual exterior permutation inversion count.
The exact modular replay passed **278943** checks over F_1009 in
dimensions 4, 8, 12, all even occupation ranks, quaternionic
frames of several depths, all increasing words, reversed words
and repeated indices. In particular the literal coefficient
checks include 2018 degree-two and 11807 degree-four words.
These finite specializations include vacuum, mismatched
occupied ranks and singular physical overlaps. They are tests
of the polynomial identity, not a substitute for its proof.

SU2CutoffNorm.lean (operator norm identity) and DiagonalPullback.lean
(three algebraic matrix transport lemmas) were replayed with Lean
4.32 trust=0 and warnings as errors, standard axioms only.
PaperMasslessRead.lean is the native Carry source draft; the separate
full native compile is still pending, and there is no gate credit here.

## Literal positive normalization and all marked ratios

Paper.Partition defines massIntegral N as the literal Berezin
integral of gaussian(onSpin chargeConj) (D=1). It is a fixed
nonzero number by mass_ne, not a coupling-dependent choice of phase.
Its absolute sign already incorporates the exact Fintype.equivFin
ordering; D=1 has Pi=P_+, so the two original normalized occupied
vectors coincide and their Fock inner product is precisely 1.
Consequently the all-word Berezin identity divided by massIntegral N
uses no undetermined orientation factor: for each homogeneous
raw word F on a fixed supported field U,

  berezin(gaussian(C_lit D_lit) * F_lit(U)) / massIntegral N
    = <mateK, native_raw_pullback(F_lit(U)) changeM(U,babyM)>.

The map native_raw_pullback uses the exterior-algebra linear
extension of the literal ordered words (not a general algebra
map after integrating auxiliary contacts). It first applies the
seam/color basis transformation and then the literal charge
sign correction already derived above. No additional i^k enters
for the literal convention. Extend by finite sums to the arbitrary
local polynomial, including the exact -6 term in each bilinear
and all gauge-dependent strength coefficients, leaving their
original order untouched. The proof is restricted to the physical
cutoff's nonzero support; the vanishing-weight complement need not
form a fermion inverse or a regular kernel.

For the native scalar convention in PaperBareBridge, let p be
exactly the number of positively ordered gauge plaquettes. Then

  native_integral(F_lit) = exp(-β*p) * latticeIntegral β c F_lit / massIntegral N.

This equality also holds for F_lit=1; by the already-existing
literal Step03 clause 3, latticeIntegral β c 1 / massIntegral N
is strictly positive for every admissible cutoff at finite N.
The native vacuum normalization is therefore positive as well,
with no need for a uniform positive mass gap, assuming the exact
raw/native receiver is closed. Divide numerator by the same native
vacuum to obtain the literal expectation for all marks. The
common factor exp(-β*p) / massIntegral N is *not* removed from
unnormalized estimates. The finite positivity supplied by this
lemma is not a quantitative relative or thermodynamic lower bound.

## Compatibility with the previously constructed centered-source chart

The companion exact ActualBilinearBasis source chooses the old charge
C_o=-C_lit and changes variables λ_lit=i λ_o. This convention is
identical to the direct literal coefficient convention: each raw degree
k picks i^k from variables and i^k from the old Berezin-to-Fock map,
which cancel for even k. In particular C_lit P_± λ_lit² becomes
C_o P_± λ_o², and the independent -6 contact is unchanged. The
existing NativeCenteredPair contact value is B(p,q)=C_o(q,p),
whose contraction with C_o P_± is exactly -6. Subtracting B via the
existing centered changeForm adds +6, canceling -6. This agrees
with the direct raw dictionary and requires neither a new fitted
contact nor an extra source phase. It is separate from the iB
unitary color-coordinate choice that changes the native donor
from -J to the literal +J. Do not apply λ rephasing twice.
The four-axis seam pullback remains necessary for every individual
odd insertion in the centered coordinate chart, including separated
mixed products. The native physical period CSide m B = More m * B
is even by Cube.natM, so the centered chart has exactly the expected
antiperiodic wrap placement.

## Actual source-level receiver decomposition

The low-level physical seam theorem is now split into the following
source receivers, deliberately avoiding any of the unbuilt expensive
Vp929 import closure:
- LiteralSeamKernel uses the actual compiled Paper.Step02 hopping,
  wilson, hermitianWilson, overlap and the existing
  YM.CF.projector_twist. The seam is a diagonal UNI; it commutes with
  spin, conjugates forward shifts by the literal matrix entries, and
  conjugates backward shifts because it is self-adjoint. The same
  literal U is Regular for either cut; both finite Wilson band
  estimates concern the regularity of U, not a continuum mass gap.
- ActualSeamConcrete chooses zed from the four-dimensional product
  of the exact ZMod seam coboundary, with actual unitStep and both
  original seam positions.
- LiteralSeam uses the actual Paper.Grassmann Gaussian substitution
  and Berezin determinant theorems, proving arbitrary polynomials
  and ordered-word coefficients with site sign pullback. No
  nonsingularity assumption on the quadratic matrix.
- LiteralCharge similarly uses i times identity and det(i I)=1
  in the full component count divisible by four, yielding the
  exact independent convention change for arbitrary polynomials.
- OrderedRawCAR and PaperMasslessRead handle the native exterior
  unitary and the literal adjoint basis, once native Fock/Index
  objects are available. The marked ratio receiver depends only
  on the already-existing Step03 finite positivity and the actual
  weighted AE equality on nonzero physical cutoff support.

These source modules are staged independently; only strict successful
native/standalone replay licenses a claim of a verified theorem.

## Exact full source-map composition (native candidate)

The native ordered slot type is Single N = (Site N × SpinIdx) ×
(Fin1 × Fin3). The explicit equivalence sameSlot deletes the
unique Fin1 coordinate and changes parentheses; its inverse inserts
0. The rectangular physical color intertwiner is spread(N,iB),
then its row equivalence is helix and its column equivalence is
sameSlot, producing one square unitary colorU on Single N.
The scalar sign Z is reindexed with sameSlot on both axes.
The full one-particle map is T=colorU*Zport, not Zport*colorU
(although block diagonal structure also yields commutation).
Start from the literal opposite-cut projector, apply Zport to
obtain the literal last-cut projector, then colorU to the native
last-cut projector. Both factors preserve positive chirality.
The exact matrix donor congruence is T J Tᵀ = C_native, with
literal J=onSpin(realForm) and constant C_native from Cfield.
It is not T J T†: this distinction fixes the donor phase.

For the column of native operators L_C=a+C a†,
Fock.twist_t/p and the composition formula of prong give
Γ(T) L_J,i Γ(T)^(-1) = Σ_j bar(T_ji) L_C,j.
Thus an arbitrary literal source row f is transformed to
f T†, precisely Paper.subst(star T.val) in row convention.
The anticommutator of raw L_i and L_j is (J_ij+J_ji)1=0;
therefore the full raw map from the Grassmann algebra is an
algebra homomorphism, via ExteriorAlgebra.lift, not just a
choice of ordered monomial expansion. The separate centered
contact map is generally not an algebra homomorphism.
Native Fock.filled_twist maps both occupied and reference
vectors simultaneously; Dial.constB identifies reference
meter mateK with filled(tickA,C_native). On a guarded raw
field NativeMasslessPhase identifies changeM with the actual
native occupied filled donor. The unitary Fock inner product
then preserves all arbitrary raw polynomials; no ordered odd
slot can be dropped or commuted without its signs.

LiteralSlotSubstitution is the explicit rectangular
Paper.Grassmann substitution matrix R_{pi}=δ_{p,sameSlot(i)},
so the relabeled quadratic form Rᵀ A R is exactly targetPort A.
The raw Grassmann reindex changes the absolute Berezin orientation
by a single constant determined by the full finite order, independent
of A, U, β and F. Normalization by D=1 massIntegral cancels that
constant. Do not claim an absolute orientation equality across
different Fintype.equivFin choices until this determinant-normalized
reindex theorem is compiled in the exact target source.

## Existing native arbitrary-seam supplier

YM/CF/Mir/Border.lean already implements edgeF, edging, fringe,
edge_jump, step_fringe, view_fringe, grade_fringe and swingFringe.
For its exact direction c=opposite, d=anticut, the defining interval
0 < (x-c).val ≤ (d-c).val is precisely N/2 < x.val ≤ N-1.
Indeed if x.val≥N/2 the difference has ordinary representative
x.val-N/2. If x.val<N/2 the modular representative is
N-(N/2-x.val)>N-1-N/2 and is outside the interval. Thus the native
fringe implements the very same explicit z(x), not an unspecified
global sign. N=2 has coincident seams and hence all signs +1.

The simpler combined source path uses T=fringePort*colorU: the
literal opposite-cut projector is first transported by the fixed
color intertwiner at its *same cut*, then by native fringe to the
actual anticut. Existing swingFringe plus projector_twist gives
the native occupied spectral projector relation; grade_fringe
preserves the donor exactly; view_fringe preserves all spin
matrices and hence the same positive chirality reference projection.
Since the fringe is a scalar site sign and colorU acts only within
site/spin, this order equals colorU*Zport but matches the source
identities directly. The actual native matter band is supplied by
plaq_lens from its original Room and Guard. Paper.part_near with
basis_iso and basis_turn transfers the same bound to adE on the
same raw links. No new regularity, physical overlap inverse or
continuum mass gap is assumed.

The exact multi-axis seam product has now passed the strict
standalone Lean replay: multiSign_sq and multiSign_seam, along
with the earlier seam_zmod and residue proof, standard axioms only.
This proves the simultaneous product identity in any finite axis
dimension. Native Border source already supplies the abstract
operator transport; the explicit interval correspondence and full
marked receiver source implementations remain native-pending.

## Strict native adjoint receiver (verified)

NativeAdjointExact.lean has now passed the direct strict Lean replay,
exit 0, on the actual assembled native source:
- OpenAI-chiral native source commit
  986dd35e0c0c930b90b0cd5886fb066ff7126be0.
- Mathlib revision 81a5d257c8e410db227a6665ed08f64fea08e997.
- leanprover/lean4:v4.32.0; flags --trust=0 -DwarningAsError=true.
- YM/CF/Lattice/Slow.lean SHA-256
  a5be03a36afa4f817d173e16a957045f31154a60ac2618a0521e1bd13fa2d2f7.
- YM/CF/Matter/Pair.lean SHA-256
  5cf24fe1b61480d602ee633ae06fb8367e551d63a6adf55b28552f1c6e7b0ea3.
- NativeAdjointExact.lean SHA-256
  e8560df8ef5b490102b3715b6162febc93d666c7286ca378890bd1d8160dea57.

The two checked theorems are actual native inter_hop_adj_exact
and projector_pair_exact. The first is an exact equality on
every link field and auxiliary argument because the adjoint color
pairing does not depend on that argument. The second uses the
actual band antiunitary estimate at error zero: only unit norms
of the auxiliary vectors and the finite Wilson-kernel plaquette
bound PlaqBound matter U (1/60). There is no residual slow-field
hypothesis and no invertibility of the massless physical overlap
or continuum mass gap. The replay log prints only propext,
Classical.choice and Quot.sound as axioms. No claimed native
startup/marked receiver gate follows merely from these two
lemmas; the full actual source remains pending.
