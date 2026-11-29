"""Exact point-source residual fixture across spins, seam, and both endpoint masses."""
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = r'''
#include "ward.cpp"
'''
# Compile the original kernel in this translation unit, with a separate test entry point.
SOURCE = '#define main original_ward_main\n' + SOURCE + r'''
#undef main
int main() {
    Lattice l(4,151,true);
    double gap=ward_cert::spatial_gap(l);
    for(int sign : {-1,1}) {
        ward_cert::Certificate cert(sign,gap);
        for(int col=0;col<12;++col) {
            int site=(col%2) ? 3 : 0;
            Field x(l.volume);
            x[site][col]=0.25;
            std::cout<<sign<<" "<<col<<" "<<std::hexfloat<<gap<<" "
                     <<cert.unit_column_error(l,site,col,x)<<"\n";
        }
    }
}
'''


def main():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root/'fixture.cpp').write_text(SOURCE)
        subprocess.run(['c++','-std=c++17','-O2','-fno-fast-math','-ffp-contract=off',
                        '-I',str(HERE),str(root/'fixture.cpp'),'-o',str(root/'fixture')],check=True)
        lines = subprocess.check_output([str(root/'fixture')],text=True).splitlines()
    assert len(lines) == 24
    pairs=set()
    for line in lines:
        s,c,g,e=line.split()
        mass=Fraction(int(s),2592)
        pairs.add((int(s),int(c)))
        h=Fraction(float.fromhex(g))+mass
        observed=Fraction(float.fromhex(e))*h
        # Distinct neighbour sites; the sum of the eight projector norm squares is four.
        residual_squared=(mass*mass+4)/16
        assert h > 0 and residual_squared <= observed**2 < residual_squared*(1+Fraction(1,10**10))
    assert pairs == {(s,c) for s in (-1,1) for c in range(12)}
    print('All 24 exact point-source residuals enclosed.')


if __name__=='__main__':
    main()
