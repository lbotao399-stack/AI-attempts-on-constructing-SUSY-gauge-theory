# Actual Euclidean strong-face roster and its deterministic count

Li Botao, project owner; OpenAI Codex U07/formal lane, 2 January 2027 UTC.
Original MovingObserver/concentration.md and
mass_gap_d01_rough_overlap_concentration_20261229/concentration.md
use the EUCLIDEAN microscopic ball B_(2R0)(x) and its fixed-width
neighborhood lifting injectively. The box implementation in
ActualTiltGeometry.lean is a deterministic coordinate-box superset,
not this exact ball. This distinction matters for a literal native
source binding. The original Tilt estimate accepts every deterministic
polynomial-size positive face subset, so a box upper bound remains
valid when explicitly used as such; it is not an exact identity of
the corresponding hot-set threshold or face amplitude. No U score.

For x on the physical periodic site torus of side n, and R=R0,
let q range over (Fin(4R+1))^4. Its integer lifted displacement is
d_a=q_a−2R. The actual lifted site is x+d reduced on the original
torus using the native coordinate equivalence. Retain exactly the q
with sum_a d_a²≤(2R)². The image is the true original Euclidean
ball B_(2R)(x). This is the native ActualEuclideanLiftSite and
actualEuclideanLiftBall drafted in the queued ActualTiltSea module.

The already strict DirectPathGeometry.periodicBox_injective proves
the whole shifted cube injects whenever 4R+1≤n. Under this condition
the ball image has a UNIQUE lift. Each |d_a|≤2R<n/2 is then the
minimal cyclic coordinate distance. Conversely if a torus site y has
sum of squared cyclic distances to x ≤(2R)², each distance is <n/2,
so its unique shortest signed integer displacement lies in
[−2R,2R]^4, and q=d+2R is a retained digit vector. This proves exact
equivalence of the integer lifted sphere and the Euclidean cyclic
metric sphere whenever the stated original no-alias condition holds.
For the required fixed-width enlargement w, choose
4R+2w+1≤n; this gives the true lift of that complete enlarged cube and
therefore the neighborhood of the ball as well. On the original fixed
physical period sequence, R grows only polynomially in y=x_N, while
n=d/a grows exponentially, so the finite-volume condition holds
after the genuine fixed-start delay already used in Concentration.

Use the exact original positive face p=(base,mu,nu), mu<nu. Its four
physical vertices are base, advance_mu base, advance_nu base and
advance_nu advance_mu base. Keep p when any one vertex belongs to the
actual lifted ball. The cardinal is at most

    24 * #(ball) ≤ 24 (4R+1)^4.

Proof without volume cost: there are six original positive orientations
mu<nu; for each given vertex y and orientation there are four possible
positive-link bases, y, retreat_mu y, retreat_nu y, and
retreat_mu retreat_nu y. The actual finite decrement retreat is the
inverse of the original periodic advance along that axis. The map
from the actual finite ball × six orientations × four vertex slots to
positive faces therefore covers exactly the prescribed roster. It may
repeat face labels, but cardinal of an image cannot exceed cardinal
of its domain. Cardinal of the ball image is at most the four-digit
cube cardinal (4R+1)^4; it need not be multiplied by the number of
possible centers. A center is prescribed in the inverse moment
estimate before summing over all actual microscopic rows.

This is exactly a deterministic face set of polynomial cardinal used
in the original tilted bound. Instantiate the arbitrary D0 argument
of the actual integrated source receiver at this Euclidean face roster
for each actual site. The original exponent z and strong threshold
64tau, and the actual 99/100 strong-face deficit remain untouched.
No statement about the probability of the hot set follows from the
geometric count alone: it still needs the actual signed normalized
rooted tilt coefficient on the same corrected physical bank and the
original concentration/observer hypotheses.

The queued ActualTiltSea.lean contains the native actual integer-lift
ball, coordinate map/no-alias injection, exact original four-vertex
face roster membership and cardinal upper. This is source-only until
its strict replay; no formal pass is claimed here. The companion
finite exact check compares the lifted ball with squared minimal
cyclic distance, brute-enumerates original positive faces and checks
all 24 incidences, including centers on the periodic seam. It also
verifies the coordinate box is strictly larger at nonzero radius.
