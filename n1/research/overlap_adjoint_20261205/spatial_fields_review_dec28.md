# Scope review of the spatial initial identity and spectral implication

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/heat_audit, distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional theorem
[XuGap.EnergyUnits.gap_of_spatial_fields](FieldMatch/SpatialGap.lean)
55–173 including section variables 31–53. I read all 35 new modules
against Kai Xu, *The Chiral Ring and the Mass Gap in Four-Dimensional
Super Yang–Mills Theory*, revision of 17 December 2026, source lines
799–815, 889–949 and 1610–1696. I found no blocking error in the
implication. No grading, cross-family approval or external human
refereeing is claimed.

| Item | Git identifier |
|---|---|
| Parent | d9eaf500c8cdff96ae92bba46204113dec8a7a04 |
| Reviewed commit | c4154b6d871eb11b810765f4c2e4caa4405b163f |
| Root tree | 75b196a6c1dfe35304fcbe0e691671d2ac845e3f |
| FieldMatch tree | 9360b984c51f24b2201f60bcf72597e4322ad243 |
| SpatialGap.lean blob | 3bb84b3f832b6d29e9d56aeef18e4f2e7472a2c5 |
| ArcExpansion.lean blob | 4c6196c2495da8f7cebdb773f6d5d908927084ef |
| Physical fields | 7b72523421c6cbf519dd818ef1742df0d329fef5 |
| Operator transfer | 03b11175347e48548a4370d8c6b165182f017add |
| Strict spin | ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8 |

## Displacement and reflection

For the ordered product write $S$ for the scalar, $A=a_n$ for the
odd current along the null ray, $T=a_d$ for the odd displacement
component, $B=b_{dn}$ for its even curl primitive and $U$ for the
middle spectral multiplier. Write $D=\partial_d$, $P=\partial_n$
and $q$ for the rotated dotted action. At fixed cuts,
$qS=0$, $qA=PS$, $qT=DS$, $qB=DA-PT$.
[DisplacementAlgebra](FieldMatch/DisplacementAlgebra.lean) 32–70 and
[OrderedDisplacement](FieldMatch/OrderedDisplacement.lean) 29–97 give
$$
\begin{aligned}
q(TUA+AUT)
 &= (DS)UA-TU(PS)+(PS)UT-AU(DS),\\
P(TUS-SUT)+q(BUS-SUB+TUA+AUT)
 &= (DA)US-SU(DA)+(DS)UA-AU(DS).
\end{aligned}
$$
I expanded the words independently. Changing the second odd product
to a minus adds $-2(PS)UT+2AU(DS)$ to the right side. The plus
arises from opposite site velocities and odd time ordering in Xu
1614–1623. Neither odd field is commuted through $U$.

In [UpperSphere](FieldMatch/UpperSphere.lean) 25–59 the upper
direction $w=(w_0,\mathbf w)$ and radius $r=e^{-t}$ give the ordered
argument $x=(rw_0,-r\mathbf w)$. The spatial displacement points
from the later site to the earlier one. For argument velocity
$y=(y_0,\mathbf y)$ and spectral momentum $p=(p^0,\mathbf p)$
the logarithmic derivatives of the two outer waves and the middle
wave are respectively
$$
 G=\frac{y_0p^0-i\langle\mathbf y,\mathbf p\rangle}{2},
 \qquad G,\qquad -2G.
$$
On a moving arc $y=(r\dot w_0,-r\dot{\mathbf w})$, giving the positive
spatial phase at the later site. This agrees with the translations
of [AxisMatch](FieldMatch/AxisMatch.lean) 72–89.
[CrossDerivative](FieldMatch/CrossDerivative.lean) 47–86 converts
the two endpoint actions into the difference of commutators.
The corresponding real tangent acts by $-i/2$ on the time derivative
and $-1/2$ on the spatial derivative in the ordered argument.
The reflection also enters the coefficient readings in
[PolarDirection](FieldMatch/PolarDirection.lean) 47–74. Its isometry
preserves the angular probability measure. I checked 50,625 integer
direction and momentum pairs for the reflected velocity signs.

For fixed external energy, field bounds $C_1(1+e)^k$,
$C_2(1+e)^l$ at internal energy $e$, integer
$n\ge 1$, $n\le e\le n+1$ with $n$ above the external cut and time separation at least
$\delta>0$, [CrossEstimate](FieldMatch/CrossEstimate.lean) 65–99
bounds the middle difference by
$$
 C_1 C_2\,3^{k+l} n^{k+l}\exp(-\delta n).
$$
[CrossUniform](FieldMatch/CrossUniform.lean) and
[SeparatedDerivative](FieldMatch/SeparatedDerivative.lean) use
the summable bound also for differentiated insertions on a compact
neighborhood within positive time. [EuclideanDifferential](FieldMatch/EuclideanDifferential.lean)
70–99 proves the differential before [ArcIntegral](FieldMatch/ArcIntegral.lean)
64–87 integrates over a fixed strictly upper arc. This argument
gives no uniform bound as $\delta$ goes to zero.

## Linearity and finite angular data

With $u=\bar z$, [SpinRows](FieldMatch/SpinRows.lean) 26–32 gives
$\overline{\mathrm{components}(\bar z)}=\mathrm{components}(z)$.
Thus the displacement component uses $z$ itself.
[ArcSpin](FieldMatch/ArcSpin.lean) 46–73 proves complex linearity
of the first integral in all spinors before normalization or
application of the null translation. I checked the double conjugation
with 2,401 Gaussian-integer spinor inputs. The second integral uses
the companion $z'=(-\bar z_1,\bar z_0)$ and the rotated quartic of
the same spin multiplet. Its descent uses $\det(z,z')=1$.
The radial linearity in [ArcWords](FieldMatch/ArcWords.lean) 70–89
is supplied separately by `ArcGradient.radial`.

[AngularModes](FieldMatch/AngularModes.lean) 27–114 assumes a
finite-dimensional continuous, antipodally even, mean-zero, total
evaluation on the unit sphere. An annihilator of all upper arc
differences is constant on the upper hemisphere, hence constant
on the lower hemisphere by evenness. Its integral vanishes. Continuity
extends zero to the equator. Totality gives the required span.
[AngularSampling](FieldMatch/AngularSampling.lean) 28–71 chooses one
linear right inverse with finite support at each input. The same
weights act on both primitives and the endpoint difference.
As a check, rational row reduction on 93 strictly upper directions
gave rank nine for differences of the trace-free quadratic modes.
All 49 equatorial evaluations tested lay in the span.

[ArcMotion](FieldMatch/ArcMotion.lean) 38–94 derives the tested
displacement from the two primitive expansions.
[PolarModes](FieldMatch/PolarModes.lean) 45–80 assumes exact eventual
affine dependence of the reflected coefficient functions on the
common modes. It recovers the mean and the nonconstant part.
The interpolation does not establish equality with Xu's inverse
sphere Laplacian followed by divergence as an operator on arbitrary
one-forms. In particular the chosen section has no proved stabilizer
equivariance. The required weight-two point representation remains
an explicit input.

## Weak endpoint and unit separation

[PolarPart](FieldMatch/PolarPart.lean) 48–84 assumes that the
difference between `inwardU` and the same reflected local series
tends to zero against **every continuous complex-linear functional**
on the band operators. This is Banach weak convergence of the
remainder. Testing just vector matrix elements in infinite dimension
would be weaker. No spatial operator norm limit of the unsubtracted
word is deduced. The equator is used for the finite coefficients.
The comparison with the spatial product is a separate hypothesis.

The angular and radial steps up to unit separation use the full
scalar. In [InwardWords](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/InwardWords.lean)
34–46 the centering parameter is zero. The factor in each radial
primitive is $e^{-t}/2$. For upper limit $b\ge0$ in logarithmic
radius $t=-\log r$,
$$
 \int_{\exp(-b)}^1 \frac{dr}{r}=\int_0^b dt.
$$
Hence [ActualSegment](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/ActualSegment.lean)
57–65 adds both integrals to the inward endpoint.
[WeakStart](FieldMatch/WeakStart.lean) 36–76 uses the common linear
finite part on the exact segment identity and uniqueness by dual
separation. The radial Wilson remainders have integrable exponential
decay in their supplied space. [WeakSegment](FieldMatch/WeakSegment.lean)
39–64 consequently obtains `startIdentity` on sufficiently low
positive bands for each retained probe. The unit word is
$v(a_{+}+a_{-})+a_{+}(S_{-}-v)+(S_{+}-v)a_{-}$, with $+$ and $-$ denoting
the two sites. It is the full $U_n(1)$ of Xu 911–912.
The subtraction in Xu 922–949 concerns the subsequent motion of
$W_r$. Replacing each spectator scalar by $S-v$ there removes the
single $r b$ term of Xu 1625–1632.

## Remaining hypotheses

- **H1.B1.** The tested angular motion is derived for this quadratic
  case. [ArcWilson](FieldMatch/ArcWilson.lean) 35–42 assumes finite
  expansions of each integrated primitive with shared coefficient
  functions and norm-vanishing errors for each fixed arc, argument and
  band. The first expansion works for all spinors. The second can
  depend on the selected probe. The pair, descendant, ordered and
  finite-mode assumptions, and the short-distance estimates required
  to supply them, remain open.
- **H1.B2.** [ArcExpansion](FieldMatch/ArcExpansion.lean) 66–97
  retains the first radial word and its linear reading, a second
  radial word, the rotation shell and frame data. For all $t\ge0$,
  matching to `inwardM` is imposed at every positive energy and
  matching to `inwardN` on sufficiently low positive bands. This
  leaves construction of the two original oriented Wilson sources
  and their common physical estimates open.
- **H1.B3.** [ArcProbe](FieldMatch/ArcProbe.lean) 80–102 supplies
  the unit identity, transfer bounds and timelike estimates for the
  same compact site. [ArcTransfer](FieldMatch/ArcTransfer.lean)
  66–91 uses the measured even primitive for both estimates.
  Polynomial cut growth, `tensorCut`, the weight-two `pointExpansion`
  of the combined local primitive and the low-energy chart reading
  remain inputs. The full gradient and null-shell conclusion from
  the original hypotheses is still open.

[StressCompact](FieldMatch/StressCompact.lean) 59–74 uses the
sixteen graded graph-projection corner relations of
[PointFamily.Local](../mass_gap_formal_20261227/LocalBounds/Continuum.lean)
4558–4563. Smooth-domain commutation alone has not supplied them.
The selected continuum sector, cyclicity, magnetic comparison,
charge, spin, normalized unit, stress and axial matching, stress
law and conservation are still required. One positive threshold
controls both vacuum cuts and invariant mass away from zero in
the selected sector, including odd states. The result gives no
construction of the interacting lattice limit. The next source
check is to produce the radial Wilson readings on the same measured
fields with the required decay and boost representation.

## Verification boundary

I used `git show`, `git diff --check`, `git cat-file --batch` and
independent Python 3.13.2 checks with `-I -B -W error`. I compared
1,383 distinct module sources with frozen Git blobs and reconstructed
the two generated imports. All 118 matching modules lie in the
`SpatialGap` import closure. The 83 previously reviewed entries
agree with `angular1`. I rechecked its 266 axiom reports, the 6,219
parent reports and 1,269 parent objects from `allfresh`. The later
operator graph with another `MagneticGap` is excluded.

The 35 new direct sources agree byte for byte with this commit.
Their 119 reports, including the endpoint, use precisely `propext`,
`Classical.choice` and `Quot.sound`. The direct driver uses
`lean -j2 --trust=0`. The recorded parent version is Lean 4.19.0,
commit 6caaee842e94. The local object manifest verifies consistency
and cannot authenticate its own provenance. I did not start another
Lean job. The separate `spatial1` replay was still running and is
excluded from this decision.

| Evidence | SHA-256 |
|---|---|
| Xu manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Source manifest](FieldMatch/Sources.sha256) | 3d696f1fbaea6ad7cc9cedc8f6023e45923c8fb16a542726a7787fcd20adad22 |
| [Matching driver](FieldMatch/verify_match.py) | 9e421658414b251ab075efe1268955815ff549019d6875fed4003232cf7e4315 |
| [Union driver](FieldMatch/verify_union.py) | f7c51ed5d006546d5651757643c521323a9fd13a0a2150269aabda747dba4b82 |
| Parent inputs | 9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0 |
| Parent audit | 45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf |
| Matching inputs | fcc5d06d3b11f196f464030437ae1f84035fc5b4de1b7723ea40c7cb3896f9e2 |
| 35 direct logs, sorted compact JSON pairs of module and SHA-256 | fa8c2db83ef88f267f566e028bc679fd2bfe8dfe7f6757ad8c0a8dac1249dbab |

Signed by OpenAI Codex GPT-6 /root/heat_audit, distinct internal
AI reviewer under Li Botao, 28 December 2026 UTC.
