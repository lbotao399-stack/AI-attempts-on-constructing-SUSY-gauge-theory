import numpy as np
G3 = 0.2527310099
def load(fn):
    rows = []
    for l in open(fn):
        if l.startswith('#') or not l.strip(): continue
        p = l.split(); rows.append((p[0], int(p[1]), int(p[2]), float(p[4] if 'f1' in fn else p[3])))
    return rows
def fit(ls, F, lo):
    ls = np.array(ls, float); F = np.array(F)
    m = ls >= lo
    A = np.vstack([ls[m], np.log(ls[m]), np.ones(m.sum())]).T
    c, *_ = np.linalg.lstsq(A, F[m], rcond=None)
    res = F[m] - A @ c
    return c, np.abs(res).max()
for tag, fns in [('F1', ['f1_canon_a.out', 'f1_canon_b.out', 'f1_canon_c.out']), ('F2', ['f2_canon_a.out', 'f2_canon_b.out'])]:
    rows = sum([load(f) for f in fns], [])
    for mu in range(4):
        r = sorted([(l, F) for (k, l, m, F) in rows if m == mu])
        ls, F = zip(*r)
        for lo in [4, 8]:
            c, mr = fit(ls, F, lo)
            print('%s canon mu=%d fit ell>=%d: c1=%.4f c0=%.4f c=%.4f  max|res|=%.1e' % (tag, mu, lo, c[0], c[1], c[2], mr))
for tag, fn in [('F1', 'f1_hier.out'), ('F2', 'f2_hier.out')]:
    rows = load(fn)
    for mu in range(4):
        r = sorted([(l, F) for (k, l, m, F) in rows if m == mu])
        ls, F = zip(*r)
        c, mr = fit(ls, F, 3)
        print('%s hier  mu=%d ell=%s: c1=%.4f c0=%.4f c=%.4f  max|res|=%.1e' % (tag, mu, ls, c[0], c[1], c[2], mr))
print('G3(0)*5=%.4f  G3(0)*6=%.4f  G3(0)=%.4f' % (5*G3, 6*G3, G3))
