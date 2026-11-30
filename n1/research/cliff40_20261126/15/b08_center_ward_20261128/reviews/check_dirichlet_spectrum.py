"""Cross-check massless W brackets, trial origins, and the wrapped patch energy."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output, run
import argparse

from check_neumann_temporal_tubes import SCALE, read_records, check_sitewise


def quaternion_product(left, right):
    a,b,c,d = left
    e,f,g,h = right
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def transport(q, value):
    conj = (q[0], *(-x for x in q[1:]))
    numerator = quaternion_product(quaternion_product(q,(0,*value)),conj)
    assert numerator[0] == 0 and all(x % 4 == 0 for x in numerator)
    return [x//4 for x in numerator[1:]]


def exact_fixture(antiperiodic, transpose=False):
    n, side, start = 6, 4, (5,5,4,3)
    quats = [(1,-1,1,1),(1,1,-1,1),(1,1,1,-1),(2,0,0,0)]
    table = [(0,0,0)]*n**4
    for local in range(side**4):
        site = sum((v+local//side**mu % side) % n*n**mu for mu,v in enumerate(start))
        table[site] = tuple((7*local+11*c+local//(3+c)) % 17-8 for c in range(3))
    energy, norm = 0, sum(sum(x*x for x in v) for v in table)
    for site, value in enumerate(table):
        for mu in range(4):
            stride = n**mu
            last = site//stride % n == n-1
            next_site = site+stride*(1-n if last else 1)
            q = quats[(site+3*mu+site//n) % 4]
            if transpose:
                q = (q[0], *(-x for x in q[1:]))
            target = transport(q, table[next_site])
            sign = -1 if antiperiodic and last and mu == 0 else 1
            energy += sum((v-sign*w)**2 for v,w in zip(value,target))
    return Fraction(energy, 2*norm)


def check_worker(physical):
    # This local fixture also replays std::mt19937_64 without generating cluster fields.
    program = r'''
int main() {
    for (int l : {24,32}) {
        std::mt19937_64 engine(941);
        for (int k=0;k<3;++k) {
            std::cout<<"origin "<<l<<" "<<k;
            for (int mu=0;mu<4;++mu) std::cout<<" "<<engine();
            std::cout<<"\n";
            engine.discard(3ULL*l*l*l*l);
        }
    }
    constexpr int n=6,l=4;
    Lattice field(n,7,false);
    Quaternion choices[]={{.5,-.5,.5,.5},{.5,.5,-.5,.5},{.5,.5,.5,-.5},{1,0,0,0}};
    for(int i=0;i<field.volume;++i) for(int mu=0;mu<4;++mu)
        field.link[i][mu]=choices[(i+3*mu+i/n)%4];
    Patch patch(field,l,{5,5,4,3});
    std::vector<Color> trial(l*l*l*l);
    for(int i=0;i<l*l*l*l;++i) for(int c=0;c<3;++c)
        trial[i][c]=(7*i+11*c+i/(3+c))%17-8;
    std::cout<<"fixture "<<std::hexfloat<<patch.certify(trial)<<"\n";
}
'''
    origins = {}
    with TemporaryDirectory() as temp:
        source, exe = Path(temp)/"review.cpp", Path(temp)/"review"
        worker, marker, _ = (physical/"dirichlet_upper.cpp").read_text().partition("\nint main(")
        assert marker
        source.write_text(worker+program)
        run(["c++","-std=c++17","-O2","-fno-fast-math","-ffp-contract=off",
             "-I",str(physical),str(source),"-o",str(exe)],check=True)
        rows = check_output([exe],text=True).splitlines()
    for line in rows[:-1]:
        name, size, which, *items = line.split()
        assert name == "origin" and len(items) == 4
        origins[int(size),int(which)] = tuple(map(int,items))
    name, endpoint = rows[-1].split()
    assert name == "fixture"
    upper = Fraction.from_float(float.fromhex(endpoint))
    exact = exact_fixture(True)
    assert 0 <= upper-exact < Fraction(1,2**36)
    assert abs(upper-exact_fixture(False)) > Fraction(1,2**20)
    assert abs(upper-exact_fixture(True,transpose=True)) > Fraction(1,2**20)
    print("Wrapped full-torus fixture:", exact, endpoint)
    return origins


def read_trials(path, origins):
    data = iter(path.read_text().splitlines())
    trials, seen = {}, set()
    for header in data:
        name, *items = header.split()
        assert name == "dirichlet"
        n, seed, hot, sweeps, side, degree, count = map(int,items)
        assert n in (36,45,54,72,81,90,108) and hot in (0,1)
        assert seed == 30000000+100*n+hot and sweeps == 48
        assert side in (24,32) and degree == 240 and count == 3
        assert (n,hot,side) not in seen
        seen.add((n,hot,side))
        for k in range(count):
            label, which, *coords, bound = next(data).split()
            assert label == "upper" and int(which) == k
            coords = tuple(map(int,coords))
            assert coords == tuple(v % n for v in origins[side,k])
            v = Fraction.from_float(float.fromhex(bound))
            assert 0 < v < 8
            trials.setdefault((n,hot),[]).append((v,side,k,coords))
    expected = {(n,hot,24) for n in (36,45,54,72,81,90,108) for hot in (0,1)}
    expected |= {(n,hot,32) for n in (36,54,72,108) for hot in (0,1)}
    assert seen == expected
    assert sum(side+c[0]>n for (n,_),tests in trials.items() for _,side,_,c in tests) == 16
    assert sum(side+max(c[1:])>n for (n,_),tests in trials.items() for _,side,_,c in tests) == 50
    return trials


def main():
    physical = Path(__file__).resolve().parents[1]/"physical_period"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records",type=Path,default=physical/"dirichlet_fields.txt")
    args = parser.parse_args()
    origins = check_worker(physical)
    trials = read_trials(args.records,origins)
    fixtures = read_records([physical/"neumann_diagonal.xz"])
    check_sitewise(physical/"neumann_site81.xz",physical/"neumann_diagonal.xz")
    for (_,n,hot,s),shifts in sorted(fixtures.items()):
        assert set(shifts) == set(range(s))
        lower = Fraction(sum(shifts.values()),s*SCALE)
        if n == 81:
            lower = Fraction((13623262,14311035)[hot],128*3*SCALE)
        upper, side, probe, _ = min(trials[n,hot])
        assert 0 < lower < upper
        print(n,hot,10**6*lower//1,-((-10**6*upper)//1),side,probe)


if __name__ == "__main__":
    main()
