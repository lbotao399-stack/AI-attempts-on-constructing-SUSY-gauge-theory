# Uniform flat pair-scale sum on a fixed-order plateau

Uses previous exact flat open interval and Rectangular ordered
internal pair ledger; source Spin history 74bd292239c35addb62e0774ca61a0914f78a452 §3,
Ends 3c27ff60b3809220492baf75556549295d15ff1b, Rectangular
99ccc444c8cc938df7160bc6f07061d8c77ef898 (6),(7).
Fix the plateau J,L (L large but independent of window length).
For ordinary **flat** compatible graph sequence, independent
of depth, the pair ledger sum has the usual power tail in
fine-site distance, including arbitrary fixed forward differences
provided each endpoint order ≤J−2.

Proof. The single-step M=B K A_F at B=1 has uniformly
analytic periodic coarse cell Fourier symbol at fixed L.
One may compute it directly as the first block of inverse
of augmented A on its fixed target space, using the band
projections and Gram inverse. Ends (4) gives singular values
bounded below by c_J/L on real domain. The analytic band
projections/column S on fixed strip and inverse analytic
continuation on a possibly smaller strip (depending only J,L)
give uniform matrix kernel exponential row/column in coarse
cell distance, exactly as for open ends. All alias counts
are fixed L here. More explicitly extend A inverse to fixed
ambient source by A^* (AA^*)^-1 on the full fixed target;
the reflected continuation is analytic, no graph pole
individually used. Then K=P_F A^*(AA^*)^-1, where P_F
selects the fine coordinate, and M its composition with
A_F. No coarse covariance singularity. In particular one-step
M has pointwise bound C_{J,L} e^{-c_{J,L}d(u,v)}
in its fine site coordinates (rescaling by fixed L if necessary).
Identity for reverse pair only changes equal-point part.

Let endpoints x,y belong to finest level t; the k-th pair
scale has R=a_r/a_t≥1, r coarser. Interval E_h and E_p
bounds proven earlier give, including fine differences i,j
at x,y, weighted row sums ≤ C_J R^{-3/2-i} and
C_J R^{-3/2-j}; coarse coordinates of endpoints differ
from x/R,y/R by at most bounded cell-center offsets.
Choose common smaller exponential exponent c to both ends
and M. For u,v at that pair scale, triangle inequality gives
d(x,y)/R ≤ d(x/R,u)+d(u,v)+d(v,y/R)+C
on the common lift. Thus
|∂_x^i ∂_y^j (E_h M_r E_p^*)(x,y)|
 ≤ C_{J,L} R^{-3-i-j} exp(-c d(x,y)/R).
The sums over u,v are paid by end row sums and M pointwise
bound (or its row norm), without number-of-sites factor.
At R=1 use single step bound and finite differences directly.

Since R grows geometrically by L≥3, the scale sum is
bounded by C_{J,L}(1+d)^{-3-i-j}. For d≥1 split R≥d
and R<d. First geometric sum ≤C d^{-3-i-j}; second use
z=d/R≥1, sum z^(3+i+j)e^-cz finite along geometric
sequence. The estimate is uniform in number of ancestors.
At fixed torus period use actual winding signs as in Ends;
the elementary bound on the periodized sum of each
exponential holds when the period contains the coarsest
cell. Equivalently use periodic shortest distance in
each one-step/interval kernel and the same triangle
inequality; image sums within these finite norms are
already paid. No attempt to bound absolute periodization
of a full infinite power kernel of exponent3 in d4.

This is a **finite flat interval covariance** bound (ordered
internal pair, NOT the final lower-level occupied ket).
No covariance positivity assumption, no absolute
massless physical inverse. Terminal read adds another
pair term with its own known source. This bound makes the
scale of an unmarked pair summable without a factor K;
connection of different birth levels uses the unbroken
open interval to their common scale first. In a perturbative
marked diagram, split each open line at its own marked
vertices, not all global marked levels, so uniform interval
constants are paid per graph segment/slot rather than
per RG layer. Actual curved stationary history,
gauge field first variation, field counterterms, coupled
unmarked activities still not proved. This supplies a
flat quantitative ingredient for long-window first-order
comparison, no actual ζ/g.

## Projected contraction required by actual Short reference

Short blob 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 §2 and
§4 (18) explicitly use M−P for regular projected letters,
not raw M. For B=1, Rectangular M P=P and P M=M, so M−P
=P M(1−P), exactly the pair matrix on regular creator
(1−P)x and remover P y. For reverse pair this is −(M−P).
At an intermediate flat graph the open particle output is
in ker H, the hole output in H; thus E_h H E_p*=0 (indeed
H E_p*=0). Accordingly exact raw ledger implies
 M_21−P=(M_1−P)+E_{h,1}(M_2−H)E_{p,1}* .
Iterate; each M_i subtracts its own true input projection.
The same local analytic one-step bounds apply to M_i−P_i,
so all direct pair-scale estimates hold without reintroducing
the forbidden unprojected reference. This is compatible with
actual Short Phase flattening; no assertion about curved
stationary projected covariance beyond true graph hypotheses.
