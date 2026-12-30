# `FreeFacts`

The facts of the free gluino multiplet `freeM` that the frame at short distance needs: the bracket of the charge with a composite field, the left rotation
from it, and four finite tables. Proved: `Recon.freeFacts` (`Recon/Proof/FreeFacts.lean`).

The 26 statements are in `Recon/Stmt/{FreeDefs,Free}.lean`, composed in `Recon/Compose/Free.lean`. The product of two fields is an algebra
map in a doubled algebra followed by a Taylor polynomial, so the odd derivations act on it by the product rule (`Ward`), and its derivative in the
distance is again a product up to higher weight (`Taylor`, `Slope`). The integral over the shell is reduced to one integral (`Parts`, `Sphere`), which
gives the rotation (`Contract`, `Flow`). For the tables, the invariants of low weight are spanned by traces of two and three letters (`Sorted`); the rest is
a finite search (`One`, `Chi`, `Low8`, `Curl9`).
