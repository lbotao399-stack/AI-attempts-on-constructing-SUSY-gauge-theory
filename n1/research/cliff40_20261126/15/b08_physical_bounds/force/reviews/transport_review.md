# Distinct analytic review: physical-scale canonical kernel comparison

27 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `/root/b08_transport_closure`.

This reviewer authored the separate `force/` time-smoothing component.
The present record is a distinct analytic review of
`transport/physical_scale_kernel_comparison.md`, including the moving-input
chain rule (27a)–(27b). It is an internal same-system AI review, not
external human review or formal proof-assistant verification. This
reviewer did not execute the transport verifier; root records its separate
frozen read-only replay.

## Conclusion

The stated complete canonical gauge-kernel comparison is correct on
its explicit real intake. The likelihood second-moment bounds (17),
(21), signed-source comparison (23), complete normalized coupling
response (27), moving-input addition (27b), and identical-downstream
depth statement (28) follow with the displayed constants.

No omitted radial covariance, path occurrence, normalized score contact,
product cross term, or moving-input chain factor was identified. The
scope paragraphs correctly retain the original changing fine/Majorana
factor, physical fine-action covariance, bad-field complement and actual
generated-history intake as missing. The result does not prove B08.

## Checks of the covariance and likelihood constants

The complete SU(2) Haar law is the entire three-sphere. Its axial
marginal is

\[
\frac{(1-t^2)^{1/2}e^{\kappa t}\,dt}
{\displaystyle\int_{-1}^{1}(1-u^2)^{1/2}e^{\kappa u}\,du},
\qquad -1<t<1.
\]

Integration of the derivative of `(1-t^2)^(3/2) exp(kappa t)` gives
`kappa E(1-t^2)=3 Et`, so each of the three transverse coordinate
variances is `Et/kappa`. The mixed covariances vanish by the rotations
and reflections fixing the chosen axis. Thus (9) is the complete
covariance matrix, not a restriction of the source or group integral.

The inherited radial estimate is used with its correct normalization:
`Var(Y)<=3/(2 beta^2)` for `Y=rho t`. Therefore the radial eigenvalue
of the Hessian of `log Z(beta M)` is at most `3/(2 rho^2)<=24`,
whereas each transverse eigenvalue is at most `beta/rho<=4 beta`.
Since the intake gives `beta>=16`, both are bounded by `4 beta`.

The reviewer separately checked the segment intake:
`||M'-M||<=g L_e/2<=1/8` and `||M||>=1/2` imply
`||M+s(M'-M)||>=1/4` throughout `0<=s<=2`. The likelihood-square
integral needs this full doubled segment; the proof retains it.
Its exact normalization is
`Z(beta(2M'-M)) Z(beta M)/Z(beta M')^2`. The second difference of
the logarithm is the double integral of its Hessian and is at most
`4 beta ||M'-M||^2<=4 L_e^2`, because `beta g^2=4`.
This confirms the coupling-independent exponent in (17).

## Independent path-count derivation

The original path is the increasing-coordinate root path, followed by
three straight edges, followed by the reverse translated root path.
The average root-path length is four. Its two occurrences plus the
three straight edges give the exact row sum eleven.

Fix a fine link of direction `nu` and its residue in a side-three cell.
It occurs in a root path only when all later coordinate residues vanish
and its own residue is zero or one. The earlier offset coordinates are
fixed; its own offset has `2-r_nu` choices and the later offsets have
`3^(3-nu)` choices. Each root path occurs in four outgoing and four
incoming coarse paths. Separately, each fine link occurs in exactly
three straight segments, obtained from the three possible positions
within the length-three segment. These are counts of traversals before
word cancellation; they remain valid with periodic traversal multiplicity.

Thus the exact column count is (19) and its maximum is
`3+8*2*27=435`. Weighted Cauchy–Schwarz gives
`11*435/81=1595/27`; multiplication by the likelihood coefficient
four yields `6380/27`. The count uses all eighty-one offsets and all
four coarse directions.

## Normalized derivative, product cross terms and moving input

Differentiating the complete density twice in (24) gives both the
product of centered scores and the scalar subtraction
`-beta Cov(Y_v,Y)`. The latter is a genuine normalization contact.
Using `sigma_v<=2|v|/sqrt(beta)` and
`sigma_Y<=sqrt(3/2)/beta`, half its total variation is at most
`|v|/sqrt(beta)+sqrt(6)|v|/sqrt(beta)`. This is the displayed
`1+sqrt(6)` coefficient, without dropping the covariance term.

The derivative of the complete product contains the same-bond mixed
mark and, for every ordered distinct pair, the input mark on one bond
and the beta mark on the other. Their total masses are zero, so the
full one-coordinate and two-coordinate alternating oscillations are
the correct bounds. The double sum in (27) includes other affected
bonds and all unaffected output bonds. The latter need no nonzero
averaging-matrix intake because their pure beta-score bound is uniform.

For (27a), `g'(beta)=-g/(2 beta)` and the generator of each single
link exponential commutes with its beta derivative. Consequently
`U'_ell{}'(beta)=-i g (A_ell dot sigma) U'_ell/(4 beta)` exactly.
The full path derivative is bounded by `g L_e/(4 beta)`. Applying
the first total-variation bound at the endpoint gives
`sqrt(beta) g L_e/(4 beta)=L_e/(2 beta)`, proving (27b) and the
coefficient `3/2+sqrt(6)`. The proof explicitly keeps the source
function's own input derivative and does not assert this chain formula
when the first input or increment is itself moving differently.

## Complete signed sources and depth

Equation (23) follows from the exact split
`E_K[R(F_U'-F_U)]+E_K[(R-1)(F_U-c)]` and the complete source-norm
Cauchy–Schwarz inequality. It retains the changing Majorana/source
factor. No source coefficient or Pfaffian is assumed positive.

For identical later transition laws, the full-history likelihood ratio
is exactly the first-step ratio at the same retained history. Every
later kernel integrates to one, so its complete second moment equals
the first-step second moment. Conditional expectation then contracts
the second moment at the final-gauge marginal. This argument does not
need good-background intake at later levels, because those transition
laws are identical in the two compared measures. Parameter derivatives
of their downstream source function remain present.

For genuinely different later laws, the separate stated uniform
conditional second-moment hypotheses imply the product bound by
backward conditional integration. They are not inferred merely from
the first-step intake. Two independent physical coarse copies give
the product of two likelihood second moments even when the full
determinant readout couples their variables.

The review therefore accepts this bounded gauge-kernel supplier while
leaving all of the explicitly stated physical comparison and B08
obligations open.
