"""Independent matrix and law computations on eight original link backgrounds.

The discrete quadrature is only for checking formulas. The original
link and determinant calculations do not simulate the interacting law.
"""
from hashlib import sha256
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[1]


def load(path, digest):
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise RuntimeError(path)
    return runpy.run_path(str(path))


w = load(root/"mass_gap_u04_actual_ward_gram_20261230"/"check_overlap.py",
         "8bc56cac469b4d901134dc84851c769de84cac89963064f9e8ae56d4d94bab1c")
laws = load(Path(__file__).with_name("check_laws.py"),
            "5c42ec702400f9b81469817eae2806144f77a86f61424a1195030a946f2308c1")
np, gram, C, I, check = (w[k] for k in ("np","gram","C","eye","check"))
J = w["b"]["G"]


def audit():
    rows = []
    for axis, angle, noise, nullity in [
            (0, 0., False, 0), (0, 0., True, 0), (0, .3, True, 0),
            (2, .5, False, 0), (0, np.pi/4-.05, True, 0), (2, np.pi/4-.003, False, 0),
            (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        d = w["link"](axis, angle, noise)
        A = C @ d
        M = gram(A)
        level = np.linalg.svd(A, compute_uv=False)**2
        check("zero modes", (level < 1e-20).sum(), nullity)
        check("index", np.trace(J @ (I-d)), 0.)
        check("GW", d+w["adj"](d),2*M)
        rows.append((d,M,level))
    for v in (.0001,.01,.0625,.5):
        central, direct, traces = [], [], []
        for d,M,a in rows:
            y = v*(1-a)/(a+v*(1-a))
            central.append(.25*np.log(a+v*(1-a)).sum())
            t2 = v/(1-v)
            R = np.linalg.solve(M+t2*I,t2*I)
            Y = (1+t2)*R-t2*I
            check("score", np.trace(Y),sum(y))
            check("quadratic", np.trace(Y @ Y),sum(y**2))
            traces.append(np.trace(Y).real/4)
            # Independent matrix read at the massive point.
            m = np.sqrt(v)
            T = gram(C @ (d+m*(I-d)))
            Y2 = np.linalg.solve(T,v*(I-M))
            check("massive read",Y,Y2)
            direct.append(.5*np.linalg.slogdet(d+m*(I-d))[1])
        check("center", np.array(central),np.array(direct))
        for h in (-.5,.25,.5):
            ends = []
            for j in (-1,1):
                m = np.sqrt((1+j*h)*v)
                logs = []
                for i,(d,M,a) in enumerate(rows):
                    z, L = np.linalg.slogdet(C @ (d+m*(I-d)))
                    check("positive square",z,1.)
                    y = v*(1-a)/(a+v*(1-a))
                    check("pressure transport", L/2-direct[i],.25*np.log1p(j*h*y).sum())
                    logs.append(L/2)
                ends.append(np.array(logs))
            # Fixed positive weights and additional balancing to resolve the toron.
            for gauge in [np.zeros(len(rows)),-np.array(central),-np.array(central)+np.arange(8)]:
                p, q = [np.exp(r+gauge-laws["scale"](r+gauge)) for r in ends]
                H, rank = laws["law"](v,h,[a for _,_,a in rows],gauge,[0]*8,[(0.,0.)]*8)
                check("measured affinity", np.sqrt(p*q).sum(),H)
                f = h*np.array(traces)
                gaps = f[:,None]-f[None,:]
                # Independent solves can reverse a numerical tie. Use an interval.
                w["bound"]("lower order", np.outer(p,q)[gaps > 1e-8].sum(),rank)
                w["bound"]("upper order", rank, np.outer(p,q)[gaps >= -1e-8].sum())
    print("PASS",sum(w["stats"].values()),"link and matrix checks",dict(w["stats"]))
    print("PASS",sum(laws["counts"].values()),"quadrature checks",dict(laws["counts"]))
    print("largest scaled matrix error %.3g" % max(w["worst"].values()))


if __name__ == "__main__":
    audit()
